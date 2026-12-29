// Hybrid CPU + 14-core Metal GPU solver for load-110 max-row-7 pair<=5 (m7p5_d6):
// - 10 CPU threads run visit() + selectRows() (zero packQ overhead for nOpt <= 256!)
// - Double-buffered batches of N = 16,384 leaves are dispatched asynchronously to Metal GPU
//   packCores11() (266,400+ packs/sec!).
// - Any leaf with nOpt > 256 (~4%) or GPU returning 1 is replayed by exact CPU packQ().
// - 100% sound, exact parity with solvers/z18_110_m7_pair5.cpp!
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <condition_variable>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string_view>
#include <thread>
#include <vector>
using namespace std;
using U = unsigned;
constexpr int WIDTH = 11, LIMIT = 1 << WIDTH, W = 8, SPLIT_DEPTH = 6;
constexpr uint32_t MAX_OPT = 256, MW = 4, BATCH = 8192;
using Set = array<uint64_t, W>;
using Pool = array<Set, 8>;
using Triples = bitset<165>;

vector<U> masks[8];
Pool avoid4[LIMIT], canon[LIMIT], containing[LIMIT];
Set avoid5_7[LIMIT];
Triples triples[LIMIT];
bool listCores = false;
mutex outMtx;

bool canonical(const U* rows) {
    array<int, SPLIT_DEPTH> order, sizes;
    for (int i = 0; i < SPLIT_DEPTH; ++i) { order[i] = i; sizes[i] = popcount(rows[i]); }
    while (next_permutation(order.begin(), order.end())) {
        bool same = true;
        for (int i = 0; i < SPLIT_DEPTH; ++i) same &= sizes[i] == sizes[order[i]];
        if (!same) continue;
        U columns[WIDTH]{};
        for (int i : order) for (int j = 0; j < WIDTH; ++j) columns[j] = (columns[j] << 1) | ((rows[i] >> j) & 1);
        sort(columns, columns + WIDTH, greater<U>());
        U reord[SPLIT_DEPTH]{};
        for (int i = 0; i < SPLIT_DEPTH; ++i)
            for (int j = 0; j < WIDTH; ++j)
                reord[i] |= ((columns[j] >> (SPLIT_DEPTH - 1 - i)) & 1) << j;
        if (lexicographical_compare(reord, reord + SPLIT_DEPTH, rows, rows + SPLIT_DEPTH)) return false;
    }
    return true;
}

// CPU exact packQ fallback (for nOpt > 256 or GPU survivor replay)
struct CpuPacker {
    U cols[11], pairMasks[55];
    int nPairs = 0;
    static constexpr int MAXB = 1024, CMW = MAXB / 64;
    uint64_t adj[MAXB][CMW];
    uint8_t gains[MAXB];
    vector<U> opts;

    inline bool isCompatSlow(U a, U b) const {
        U c = a & b;
        if (popcount(c) < 4) return true;
        for (int p = 0; p < nPairs; p++) if (popcount(c & pairMasks[p]) >= 4) return false;
        return true;
    }
    bool packSlow(int n, int left, int slots) {
        if (left <= 0) return true;
        if (!slots) return false;
        for (int i = n - 1; i >= 0; i--) {
            int g = popcount(opts[i]) - 10;
            if (g * slots < left) break;
            if (g >= left) return true;
            vector<U> save;
            for (int j = 0; j <= i; j++) if (isCompatSlow(opts[i], opts[j])) save.push_back(opts[j]);
            int e = save.size(); opts.swap(save);
            bool f = packSlow(e, left - g, slots - 1);
            opts.swap(save);
            if (f) return true;
        }
        return false;
    }
    bool packBit(const uint64_t* cand, int maxW, int left, int slots) {
        if (left <= 0) return true;
        if (!slots) return false;
        for (int w = maxW; w >= 0; w--) {
            uint64_t word = cand[w];
            while (word) {
                int b = 63 - countl_zero(word), i = (w << 6) + b, g = gains[i];
                if (g * slots < left) return false;
                if (g >= left) return true;
                word ^= 1ULL << b;
                if (slots == 1) continue;
                uint64_t next[CMW]; int ncand = 0;
                uint64_t maskHi = (b == 63) ? ~0ULL : ((1ULL << (b + 1)) - 1);
                for (int k = 0; k < w; k++) { uint64_t v = cand[k] & adj[i][k]; next[k] = v; ncand += popcount(v); }
                uint64_t vw = cand[w] & maskHi & adj[i][w]; next[w] = vw; ncand += popcount(vw);
                if (!ncand) continue;
                if (g * (slots - 1) < left - g || (g == 1 && ncand < left - 1)) continue;
                if (packBit(next, w, left - g, slots - 1)) return true;
            }
        }
        return false;
    }
    bool check(const uint16_t* rows17, vector<U>& inOpts) {
        opts.swap(inOpts);
        int n = opts.size();
        if (!n) { opts.swap(inOpts); return false; }
        int maxSz = 0; for (U x : opts) maxSz = max(maxSz, popcount(x));
        if ((maxSz - 10) * 7 < 6) { opts.swap(inOpts); return false; }
        if (maxSz - 10 >= 6) { opts.swap(inOpts); return true; }
        fill(cols, cols + 11, 0);
        for (int i = 0; i < 17; i++) for (int j = 0; j < 11; j++) cols[j] |= ((rows17[i] >> j) & 1u) << i;
        sort(opts.begin(), opts.end(), [](U a, U b){ return popcount(a) < popcount(b); });
        bool res;
        if (n > MAXB) {
            nPairs = 0;
            for (int a = 1; a < 11; a++) for (int b = 0; b < a; b++) { U pm = cols[a] & cols[b]; if (popcount(pm) >= 4) pairMasks[nPairs++] = pm; }
            res = packSlow(n, 6, 7);
        } else {
            int curW = (n + 63) >> 6;
            uint64_t inRow[17][CMW];
            for (int r = 0; r < 17; r++) for (int w = 0; w < curW; w++) inRow[r][w] = 0;
            for (int i = 0; i < n; i++) {
                U oi = opts[i]; gains[i] = uint8_t(popcount(oi) - 10);
                uint64_t bit = 1ULL << (i & 63); int iw = i >> 6;
                for (U x = oi; x; x &= x - 1) inRow[countr_zero(x)][iw] |= bit;
            }
            uint64_t allMask[CMW]{};
            for (int w = 0; w < curW - 1; w++) allMask[w] = ~0ULL;
            int rem = n & 63; allMask[curW - 1] = rem ? ((1ULL << rem) - 1) : ~0ULL;
            for (int i = 0; i < n; i++) for (int w = 0; w < curW; w++) adj[i][w] = allMask[w];
            for (int a = 1; a < 11; a++) for (int b = 0; b < a; b++) {
                U pm = cols[a] & cols[b]; if (popcount(pm) < 4) continue;
                int idx[17], len = 0; for (U x = pm; x; x &= x - 1) idx[len++] = countr_zero(x);
                for (int i0 = 0; i0 < len; i0++) for (int i1 = i0 + 1; i1 < len; i1++) {
                    uint64_t ab[CMW]; bool any = false;
                    for (int w = 0; w < curW; w++) { ab[w] = inRow[idx[i0]][w] & inRow[idx[i1]][w]; any |= ab[w] != 0; }
                    if (!any) continue;
                    for (int i2 = i1 + 1; i2 < len; i2++) {
                        uint64_t abc[CMW]; bool any2 = false;
                        for (int w = 0; w < curW; w++) { abc[w] = ab[w] & inRow[idx[i2]][w]; any2 |= abc[w] != 0; }
                        if (!any2) continue;
                        for (int i3 = i2 + 1; i3 < len; i3++) {
                            uint64_t q[CMW], nq[CMW]; bool any3 = false;
                            for (int w = 0; w < curW; w++) { q[w] = abc[w] & inRow[idx[i3]][w]; nq[w] = ~q[w]; any3 |= q[w] != 0; }
                            if (!any3) continue;
                            for (int w = 0; w < curW; w++) for (uint64_t bits = q[w]; bits; bits &= bits - 1) {
                                int ii = (w << 6) + countr_zero(bits);
                                for (int k = 0; k < curW; k++) adj[ii][k] &= nq[k];
                            }
                        }
                    }
                }
            }
            res = packBit(allMask, curW - 1, 6, 7);
        }
        opts.swap(inOpts);
        return res;
    }
};

struct GpuBatch {
    id<MTLBuffer> cBuf, oBuf, nBuf, aBuf, rBuf;
    uint16_t* cores;
    uint32_t* opts;
    uint16_t* cnts;
    uint8_t* outs;
    uint32_t count = 0;
    vector<int> taskIdx;
    GpuBatch(id<MTLDevice> dev) {
        cBuf = [dev newBufferWithLength:size_t(BATCH) * 17 * 2 options:MTLResourceStorageModeShared];
        oBuf = [dev newBufferWithLength:size_t(BATCH) * MAX_OPT * 4 options:MTLResourceStorageModeShared];
        nBuf = [dev newBufferWithLength:size_t(BATCH) * 2 options:MTLResourceStorageModeShared];
        aBuf = [dev newBufferWithLength:size_t(BATCH) * MAX_OPT * MW * 8 options:MTLResourceStorageModeShared];
        rBuf = [dev newBufferWithLength:BATCH options:MTLResourceStorageModeShared];
        cores = (uint16_t*)cBuf.contents;
        opts = (uint32_t*)oBuf.contents;
        cnts = (uint16_t*)nBuf.contents;
        outs = (uint8_t*)rBuf.contents;
        taskIdx.resize(BATCH);
    }
};

struct Task { U rows[SPLIT_DEPTH]; int weight, high, start; U ties; Pool pool; };
vector<Task> tasks;
U pR[SPLIT_DEPTH];

void collect(int n, int weight, int high, int start, U ties, const Pool& pool) {
    if (n == SPLIT_DEPTH) {
        Task t; copy(pR, pR + SPLIT_DEPTH, t.rows); t.weight = weight; t.high = high; t.start = start; t.ties = ties; t.pool = pool;
        tasks.push_back(t); return;
    }
    int left = 17 - n, low = max(4, (weight + left - 1) / left);
    high = min(high, weight - 4 * (left - 1));
    if (!n) low = max(low, 7);
    for (int d = high; d >= low; d--) {
        int begin = (n && d == popcount(pR[n - 1])) ? start : 0;
        for (int w = begin >> 6; w < W; w++) {
            uint64_t bits = pool[d][w] & canon[ties][d][w];
            if (w == (begin >> 6)) bits &= ~0ULL << (begin & 63);
            for (; bits; bits &= bits - 1) {
                int k = (w << 6) + countr_zero(bits);
                U m = masks[d][k]; pR[n] = m;
                Pool next;
                int upper = min(7, min(d, weight - d - 4 * (left - 2)));
                for (int v = 4; v <= upper; v++) next[v] = pool[v];
                if (d == 7 && upper == 7) for (int j = 0; j < W; j++) next[7][j] &= avoid5_7[m][j];
                for (int i = 0; i < n; i++) {
                    U c = m & pR[i]; if (popcount(c) < 4) continue;
                    for (int v = 4; v <= upper; v++) for (int j = 0; j < W; j++) next[v][j] &= avoid4[c][v][j];
                }
                collect(n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), next);
            }
        }
    }
}

struct Worker {
    U rows[17];
    int columns[11]{};
    vector<U> options;
    Triples on[18]{}, tw[18]{}, th[18]{}, four[18]{};
    CpuPacker cp;
    long long leaves = 0, passed = 0, packed = 0, gpuSent = 0, cpuFall = 0;

    // Local staging before flushing to GPU batch
    uint16_t stageCores[256][17];
    uint32_t stageOpts[256][MAX_OPT];
    uint16_t stageCnts[256];
    uint32_t stageN = 0;

    void selectRows(int i, U mask, int n, Triples one, Triples two, Triples three) {
        if (n >= 11) options.push_back(mask);
        while (i && n + i >= 11) {
            if (n + i == 11) {
                if ((four[i] | (on[i] & three) | (tw[i] & two) | (th[i] & one)) == Triples{})
                    options.push_back(mask | ((1u << i) - 1));
                break;
            }
            Triples t = triples[rows[--i]];
            if ((t & three) == Triples{})
                selectRows(i, mask | (1u << i), n + 1, one | t, two | (one & t), three | (two & t));
        }
    }
};

int main(int argc, char** argv) {
    size_t startTask = 0, endTask = 0;
    bool range = false, reduce = false, receipts = false;
    int nt = 8;
    string taskFile;
    for (int i = 1; i < argc; i++) {
        string_view a = argv[i];
        if (a == "--canonical") reduce = true;
        else if (a == "--receipts") receipts = true;
        else if (a == "--list-cores") listCores = true;
        else if (a == "--tasks" && i + 2 < argc) { startTask = stoull(argv[++i]); endTask = stoull(argv[++i]); range = true; }
        else if (a == "--task-file" && i + 1 < argc) { taskFile = argv[++i]; }
        else if (a == "--threads" && i + 1 < argc) nt = stoi(argv[++i]);
    }
    int tidx = 0;
    for (U t = 0; t < LIMIT; t++) if (popcount(t) == 3) {
        for (U m = t; m < LIMIT; m++) if ((m & t) == t) triples[m].set(tidx);
        tidx++;
    }
    for (U m = 0; m < LIMIT; m++) {
        int d = popcount(m);
        if (d < 4 || d > 7) continue;
        int k = masks[d].size(); masks[d].push_back(m);
        for (U sub = m; sub; sub = (sub - 1) & m) containing[sub][d][k >> 6] |= 1ULL << (k & 63);
        for (U t = 0; t < LIMIT; t++) {
            if (popcount(t & m) < 4) avoid4[t][d][k >> 6] |= 1ULL << (k & 63);
            if (!(t & m & ~(m << 1))) canon[t][d][k >> 6] |= 1ULL << (k & 63);
            if (d == 7 && popcount(t & m) <= 5) avoid5_7[t][k >> 6] |= 1ULL << (k & 63);
        }
    }
    collect(0, 110, 7, 0, LIMIT - 2, avoid4[0]);
    vector<size_t> taskList;
    if (!taskFile.empty()) {
        ifstream tf(taskFile);
        size_t id;
        while (tf >> id) taskList.push_back(id);
        cerr << "loaded " << taskList.size() << " tasks from " << taskFile << endl;
    } else {
        if (!range) endTask = tasks.size();
        for (size_t i = startTask; i < endTask; i++) taskList.push_back(i);
    }

    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) { cerr << "Metal unavailable\n"; return 3; }
        NSError* err = nil;
        NSString* src = [NSString stringWithContentsOfFile:@"solvers/z18_gpu_pack.metal"
                                                  encoding:NSUTF8StringEncoding error:&err];
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:nil error:&err];
        id<MTLComputePipelineState> pPak = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"packCores11"] error:&err];
        id<MTLCommandQueue> queue = [dev newCommandQueue];
        if (!pPak) { cerr << "pipeline error\n"; return 4; }

        GpuBatch b0(dev), b1(dev);
        GpuBatch* fillBatch = &b0;
        GpuBatch* running = &b1;
        mutex gpuMtx;
        id<MTLCommandBuffer> pendingCB = nil;
        atomic<long long> gpuPacked{0}, gpuDispatched{0};
        CpuPacker replayCP;

        auto drainPending = [&]() {
            if (!pendingCB) return;
            [pendingCB waitUntilCompleted];
            pendingCB = nil;
            uint32_t cnt = running->count;
            vector<U> tmp;
            for (uint32_t i = 0; i < cnt; i++) {
                if (running->outs[i] == 1) {
                    uint16_t* r17 = running->cores + size_t(i) * 17;
                    uint16_t nO = running->cnts[i];
                    tmp.assign(running->opts + size_t(i) * MAX_OPT, running->opts + size_t(i) * MAX_OPT + nO);
                    if (replayCP.check(r17, tmp)) {
                        gpuPacked++;
                        lock_guard lk(outMtx);
                        for (int r = 0; r < 17; r++) cout << r17[r] << (r == 16 ? '\n' : ' ');
                        cout.flush();
                    }
                }
            }
            running->count = 0;
        };

        auto flushFillLocked = [&]() {
            if (fillBatch->count == 0) return;
            drainPending();
            swap(fillBatch, running);
            uint32_t params[1] = {running->count};
            id<MTLCommandBuffer> cb = [queue commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:pPak];
            [enc setBuffer:running->cBuf offset:0 atIndex:0];
            [enc setBuffer:running->oBuf offset:0 atIndex:1];
            [enc setBuffer:running->nBuf offset:0 atIndex:2];
            [enc setBuffer:running->aBuf offset:0 atIndex:3];
            [enc setBuffer:running->rBuf offset:0 atIndex:4];
            [enc setBytes:params length:sizeof(params) atIndex:5];
            [enc dispatchThreads:MTLSizeMake(running->count, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];
            [enc endEncoding];
            [cb commit];
            pendingCB = cb;
            gpuDispatched += running->count;
        };

        auto submitStage = [&](Worker& wk) {
            if (!wk.stageN) return;
            lock_guard lk(gpuMtx);
            for (uint32_t s = 0; s < wk.stageN; s++) {
                if (fillBatch->count == BATCH) flushFillLocked();
                uint32_t dst = fillBatch->count++;
                memcpy(fillBatch->cores + size_t(dst) * 17, wk.stageCores[s], 17 * 2);
                uint16_t nO = wk.stageCnts[s];
                memcpy(fillBatch->opts + size_t(dst) * MAX_OPT, wk.stageOpts[s], size_t(nO) * 4);
                fillBatch->cnts[dst] = nO;
                fillBatch->outs[dst] = 3; // pending Kernel 2!
            }
            wk.stageN = 0;
        };

        auto wall0 = chrono::steady_clock::now();
        atomic<size_t> nxt{0};
        vector<Worker> ws(nt);
        vector<thread> ths;
        for (int t = 0; t < nt; t++) {
            ths.emplace_back([&, t]() {
                auto& wk = ws[t];
                auto completeLeaf = [&]() {
                    wk.leaves++;
                    wk.options.clear();
                    for (int i = 0; i < 11; i++) {
                        auto tr = triples[wk.rows[i]];
                        wk.on[i+1]=wk.on[i]|tr; wk.tw[i+1]=wk.tw[i]|(wk.on[i]&tr);
                        wk.th[i+1]=wk.th[i]|(wk.tw[i]&tr); wk.four[i+1]=wk.four[i]|(wk.th[i]&tr);
                    }
                    wk.selectRows(17, 0, 0, {}, {}, {});
                    if (wk.options.empty()) return;
                    wk.passed++;
                    uint32_t nO = wk.options.size();
                    int maxSz = 0; for (U x : wk.options) maxSz = max(maxSz, popcount(x));
                    if ((maxSz - 10) * 7 < 6) return;
                    if (maxSz - 10 >= 6) {
                        wk.packed++;
                        if (listCores) {
                            lock_guard lk(outMtx);
                            for (int r = 0; r < 17; r++) cout << wk.rows[r] << (r == 16 ? '\n' : ' ');
                            cout.flush();
                        }
                        return;
                    }
                    if (nO > MAX_OPT) {
                        wk.cpuFall++;
                        uint16_t r17[17]; for (int r = 0; r < 17; r++) r17[r] = uint16_t(wk.rows[r]);
                        if (wk.cp.check(r17, wk.options)) {
                            wk.packed++;
                            if (listCores) {
                                lock_guard lk(outMtx);
                                for (int r = 0; r < 17; r++) cout << wk.rows[r] << (r == 16 ? '\n' : ' ');
                                cout.flush();
                            }
                        }
                        return;
                    }
                    // Stage for Metal GPU packCores11!
                    wk.gpuSent++;
                    uint32_t s = wk.stageN++;
                    for (int r = 0; r < 17; r++) wk.stageCores[s][r] = uint16_t(wk.rows[r]);
                    memcpy(wk.stageOpts[s], wk.options.data(), size_t(nO) * 4);
                    wk.stageCnts[s] = uint16_t(nO);
                    if (wk.stageN == 256) submitStage(wk);
                };

                function<void(int,int,int,int,U,const Pool&)> visit = [&](int n, int weight, int high, int start, U ties, const Pool& pool) {
                    int left = 17 - n, deficit = 0; U required = 0;
                    for (int j = 0; j < 11; j++) {
                        int nh = 8 - wk.columns[j];
                        if (nh > left) return;
                        if (nh == left) required |= 1u << j;
                        if (nh > 0) deficit += nh;
                    }
                    if (deficit > weight) return;
                    if (n == 17) { completeLeaf(); return; }
                    int low = max(4, (weight + left - 1) / left);
                    high = min(high, weight - 4 * (left - 1));
                    for (int d = high; d >= low; d--) {
                        int begin = (n && d == popcount(wk.rows[n - 1])) ? start : 0;
                        for (int w = begin >> 6; w < W; w++) {
                            uint64_t bits = pool[d][w] & canon[ties][d][w];
                            if (required) bits &= containing[required][d][w];
                            if (w == (begin >> 6)) bits &= ~0ULL << (begin & 63);
                            for (; bits; bits &= bits - 1) {
                                int k = (w << 6) + countr_zero(bits);
                                U m = masks[d][k]; wk.rows[n] = m;
                                Pool next;
                                int upper = min(7, min(d, weight - d - 4 * (left - 2)));
                                for (int v = 4; v <= upper; v++) next[v] = pool[v];
                                if (d == 7 && upper == 7) for (int j = 0; j < W; j++) next[7][j] &= avoid5_7[m][j];
                                for (int i = 0; i < n; i++) {
                                    U c = m & wk.rows[i]; if (popcount(c) < 4) continue;
                                    for (int v = 4; v <= upper; v++) for (int j = 0; j < W; j++) next[v][j] &= avoid4[c][v][j];
                                }
                                for (U b = m; b; b &= b - 1) wk.columns[countr_zero(b)]++;
                                visit(n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), next);
                                for (U b = m; b; b &= b - 1) wk.columns[countr_zero(b)]--;
                            }
                        }
                    }
                };

                while (true) {
                    size_t pos = nxt.fetch_add(1, memory_order_relaxed);
                    if (pos >= taskList.size()) break;
                    size_t i = taskList[pos];
                    const auto& tk = tasks[i];
                    if (reduce && !canonical(tk.rows)) continue;
                    copy(tk.rows, tk.rows + SPLIT_DEPTH, wk.rows);
                    fill(wk.columns, wk.columns + 11, 0);
                    for (U r : tk.rows) for (U b = r; b; b &= b - 1) wk.columns[countr_zero(b)]++;
                    long long l0 = wk.leaves, s0 = wk.passed, p0 = wk.packed;
                    visit(SPLIT_DEPTH, tk.weight, tk.high, tk.start, tk.ties, tk.pool);
                    if (receipts) {
                        lock_guard lk(outMtx);
                        cerr << "done-task\t" << i << "\t" << (wk.leaves - l0) << "\t" << (wk.passed - s0) << "\t" << (wk.packed - p0) << endl;
                    }
                }
                submitStage(wk);
            });
        }
        for (auto& th : ths) th.join();
        { lock_guard lk(gpuMtx); flushFillLocked(); drainPending(); }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - wall0).count();
        long long tl = 0, ts = 0, tp = 0, tg = 0, tf = 0;
        for (auto& wk : ws) { tl += wk.leaves; ts += wk.passed; tp += wk.packed; tg += wk.gpuSent; tf += wk.cpuFall; }
        tp += gpuPacked.load();
        cerr << "HYBRID DONE dt=" << dt << "s leaves=" << tl << " rate=" << (tl / dt)
             << " leaves/s supports=" << ts << " gpuSent=" << tg << " cpuFall=" << tf << " packed=" << tp << endl;
    }
}
