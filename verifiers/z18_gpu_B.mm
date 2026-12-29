// Independent Verifier B (Hybrid CPU + 14-core Metal GPU) for Zarankiewicz z(18,18;4,4) load-110 cores.
// Preserves verifiers/z18_anchor.cpp's distinct algorithms:
//   - Row pruning via fours[] / used[] / covers[] (NOT Solver A's avoid4/avoid5_7 pools)
//   - Outside-column generation via reverse-order choose(17, 0, 0, ...)
//   - Final packing decision verified by direct 4-row intersection compatible(chosen[j] & x)
// Speedup:
//   - Offloads nOpt <= 256 leaves (~96%) to Metal GPU packCores11() via triple-buffered ring (BATCH=16384).
//   - Every GPU hit (out == 1), overflow (out == 2), or nOpt > 256 is re-checked by direct compatible()+pack() on CPU.
//   - Compile with -DELEVEN -DSPLIT_D=6 (or SPLIT_D=5).
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <string_view>
#include <thread>
#include <vector>
using namespace std;
using U = unsigned;

constexpr int width = 11, maxLoad = 112, previous = 106;
#ifndef SPLIT_D
#define SPLIT_D 6
#endif
constexpr int SPLIT_DEPTH = SPLIT_D;
constexpr int limit = 1 << width;
constexpr uint32_t MAX_OPT = 256, MW = 4, BATCH = 16384, STAGE = 64;

constexpr int MWORDS = limit / 64;
struct Masks {
    uint64_t w[MWORDS]{};
    Masks& set() { for (int i = 0; i < MWORDS; ++i) w[i] = ~0ULL; return *this; }
    Masks& set(U bit) { w[bit >> 6] |= 1ULL << (bit & 63); return *this; }
    Masks& operator&=(const Masks& o) { for (int i = 0; i < MWORDS; ++i) w[i] &= o.w[i]; return *this; }
    Masks operator&(const Masks& o) const { Masks r; for (int i = 0; i < MWORDS; ++i) r.w[i] = w[i] & o.w[i]; return r; }
    Masks operator~() const { Masks r; for (int i = 0; i < MWORDS; ++i) r.w[i] = ~w[i]; return r; }
    void andNot(const Masks& o) { for (int i = 0; i < MWORDS; ++i) w[i] &= ~o.w[i]; }
};

struct T165 {
    uint64_t a = 0, b = 0, c = 0;
    inline bool none() const { return (a | b | c) == 0; }
    inline void set(int bit) {
        if (bit < 64) a |= 1ULL << bit;
        else if (bit < 128) b |= 1ULL << (bit - 64);
        else c |= 1ULL << (bit - 128);
    }
    inline T165 operator|(const T165& o) const { return {a | o.a, b | o.b, c | o.c}; }
    inline T165 operator&(const T165& o) const { return {a & o.a, b & o.b, c & o.c}; }
    inline bool disjoint(const T165& o) const { return ((a & o.a) | (b & o.b) | (c & o.c)) == 0; }
};

Masks degreeSet[width + 1], covers[limit], ordered[limit];
vector<int> fours[limit];
T165 triples[limit];

int target = 110, fixedDegree = 0, edgeTarget = 197, minColumn = 8;
int pair7Max = width;
int pair7Min = -1;
bool listCores = false, doCanon = false, receipts = false, cpuOnly = false;
int nThreads = 10;
size_t startTask = 0, endTask = 0;
bool hasTaskRange = false;
string taskFile;
mutex outMtx;

bool is_canonical(const array<U, SPLIT_DEPTH>& rows) {
    array<int, SPLIT_DEPTH> ord, sz;
    for (int i = 0; i < SPLIT_DEPTH; ++i) {
        ord[i] = i;
        sz[i] = popcount(rows[i]);
    }
    while (next_permutation(ord.begin(), ord.end())) {
        bool ok = true;
        for (int i = 0; i < SPLIT_DEPTH; ++i) {
            if (sz[i] != sz[ord[i]]) { ok = false; break; }
        }
        if (!ok) continue;
        array<U, width> cols{};
        for (int i = 0; i < SPLIT_DEPTH; ++i) {
            U r = rows[ord[i]];
            for (int j = 0; j < width; ++j)
                cols[j] = (cols[j] << 1) | ((r >> j) & 1u);
        }
        sort(cols.begin(), cols.end(), greater<U>());
        array<U, SPLIT_DEPTH> reord{};
        for (int i = 0; i < SPLIT_DEPTH; ++i) {
            U m = 0;
            int shift = SPLIT_DEPTH - 1 - i;
            for (int j = 0; j < width; ++j)
                m |= ((cols[j] >> shift) & 1u) << j;
            reord[i] = m;
        }
        bool asc = true;
        for (int i = 1; i < SPLIT_DEPTH; ++i) {
            if (sz[i] == sz[i - 1] && reord[i] < reord[i - 1]) { asc = false; break; }
        }
        if (asc && reord < rows) return false;
    }
    return true;
}

// Direct 4-row intersection verifier (NO forbidden-quadruple bitset-OR).
struct DirectPacker {
    U row[17]{};
    U chosen[8]{};
    vector<U> columns;

    bool compatible(U m) const {
        for (U a = m; a; a &= a - 1)
            for (U b = a & (a - 1); b; b &= b - 1)
                for (U c = b & (b - 1); c; c &= c - 1) {
                    U common = row[countr_zero(a)] & row[countr_zero(b)] & row[countr_zero(c)];
                    if (popcount(common) < 2) continue;
                    for (U d = c & (c - 1); d; d &= d - 1)
                        if (popcount(common & row[countr_zero(d)]) >= 2) return false;
                }
        return true;
    }

    bool pack(int index, int count, int excess) {
        if (excess >= edgeTarget - 180 + 9 * width - target) return true;
        if (count == 18 - width) return false;
        int sz = int(columns.size());
        for (int i = index; i < sz; ++i) {
            U x = columns[i];
            bool ok = true;
            for (int j = 0; j < count; ++j)
                if (!compatible(chosen[j] & x)) { ok = false; break; }
            if (!ok) continue;
            chosen[count] = x;
            if (pack(i, count + 1, excess + popcount(x) - 10)) return true;
        }
        return false;
    }

    bool check(const uint16_t* r17, const vector<U>& cols) {
        for (int i = 0; i < 17; ++i) row[i] = r17[i];
        columns = cols;
        return pack(0, 0, 0);
    }
};

struct GpuBatch {
    id<MTLBuffer> cBuf, oBuf, nBuf, aBuf, rBuf;
    uint16_t* cores;
    uint32_t* opts;
    uint16_t* cnts;
    uint8_t* outs;
    uint32_t count = 0;
    id<MTLCommandBuffer> cb = nil;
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
    }
};

struct Task {
    array<U, SPLIT_DEPTH> rows{};
    int left = 0, upper = 0;
    U ties = 0;
    Masks avail;
    array<int, width> colCnt{};
    bool hasHighPair = false;
};

vector<Task> tasks;
int genUsed[limit]{};
int genCol[width]{};
array<U, SPLIT_DEPTH> genRow{};

void gen_tasks(int n, int left, int upper, U ties, const Masks& available, bool hasHighPair) {
    if (minColumn) {
        int deficit = 0;
        for (int j = 0; j < width; ++j) {
            int needHere = minColumn - genCol[j];
            if (needHere > 17 - n) return;
            deficit += max(0, needHere);
        }
        if (deficit > left) return;
    }
    U required = 0;
    if (minColumn) {
        for (int j = 0; j < width; ++j)
            if (minColumn - genCol[j] == 17 - n) required |= 1u << j;
    }
    if (n == SPLIT_DEPTH) {
        Task tk;
        tk.rows = genRow;
        tk.left = left;
        tk.upper = upper;
        tk.ties = ties;
        tk.avail = available;
        for (int j = 0; j < width; ++j) tk.colCnt[j] = genCol[j];
        tk.hasHighPair = hasHighPair;
        tasks.push_back(tk);
        return;
    }
    int minRow = target - previous;
    int high = min(upper, left - (16 - n) * minRow);
    if (pair7Min >= 0 && !hasHighPair && high < 7 && (17 - n) < 2) return;
    for (int d = high; d * (17 - n) >= left; --d) {
        if (n == 0 && fixedDegree && d != fixedDegree) continue;
        Masks choices = degreeSet[d] & available & ordered[ties];
        for (int wi = 0; wi < MWORDS; ++wi)
        for (uint64_t bits = choices.w[wi]; bits; bits &= bits - 1) {
            U x = (wi << 6) + countr_zero(bits);
            if ((x & required) != required) continue;
            if (n > 0 && d == upper && x < genRow[n - 1]) continue;
            if (d == 7 && pair7Max < 7) {
                bool bad = false;
                for (int k = 0; k < n; ++k)
                    if (popcount(genRow[k]) == 7 && popcount(genRow[k] & x) > pair7Max) { bad = true; break; }
                if (bad) continue;
            }
            bool nhp = hasHighPair;
            if (pair7Min >= 0 && !nhp && d == 7) {
                for (int k = 0; k < n; ++k)
                    if (popcount(genRow[k]) == 7 && popcount(genRow[k] & x) >= pair7Min) { nhp = true; break; }
            }
            Masks future = available;
            for (int f : fours[x]) if (++genUsed[f] == 2) future.andNot(covers[f]);
            genRow[n] = x;
            if (minColumn)
                for (U b = x; b; b &= b - 1) ++genCol[countr_zero(b)];
            gen_tasks(n + 1, left - d, d, ties & ~(x ^ (x << 1)), future, nhp);
            if (minColumn)
                for (U b = x; b; b &= b - 1) --genCol[countr_zero(b)];
            for (int f : fours[x]) genUsed[f]--;
        }
    }
}

struct Worker {
    U row[17]{};
    int used[limit]{};
    int columnCounts[width]{};
    vector<U> columns;
    DirectPacker dp;
    long long live = 0, packed = 0, leaves = 0, gpuSent = 0, cpuFall = 0;

    uint16_t stageCores[STAGE][17];
    uint32_t stageOpts[STAGE][MAX_OPT];
    uint16_t stageCnts[STAGE];
    uint32_t stageN = 0;

    // Independent reverse-order choose() with register T165.
    void choose(int i, U subset, int n, T165 once, T165 twice, T165 thrice) {
        if (n >= 11) columns.push_back(subset);
        while (n + i >= 11 && i > 0) {
            const T165& t = triples[row[--i]];
            if (t.disjoint(thrice))
                choose(i, subset | (1u << i), n + 1, once | t, twice | (once & t), thrice | (twice & t));
        }
    }
};

int main(int argc, char** argv) {
    vector<string_view> pos;
    for (int i = 1; i < argc; ++i) {
        string_view a = argv[i];
        if (a == "--list-cores") listCores = true;
        else if (a == "--canonical") doCanon = true;
        else if (a == "--receipts") receipts = true;
        else if (a == "--cpu-only") cpuOnly = true;
        else if (a == "--min-column" && i + 1 < argc) minColumn = stoi(argv[++i]);
        else if (a == "--pair7-max" && i + 1 < argc) pair7Max = stoi(argv[++i]);
        else if (a == "--pair7-min" && i + 1 < argc) pair7Min = stoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) nThreads = max(1, stoi(argv[++i]));
        else if (a == "--task-file" && i + 1 < argc) taskFile = argv[++i];
        else if (a == "--tasks" && i + 2 < argc) {
            hasTaskRange = true;
            startTask = stoull(argv[++i]);
            endTask = stoull(argv[++i]);
        } else pos.push_back(a);
    }
    if (pos.size() != 2 && pos.size() != 3) {
        cerr << "Usage: " << argv[0] << " TARGET FIXED_DEG [EDGE_TARGET] [flags]\n";
        return 2;
    }
    target = stoi(string(pos[0]));
    fixedDegree = stoi(string(pos[1]));
    edgeTarget = pos.size() == 3 ? stoi(string(pos[2])) : 197;
    if (target != 110 || edgeTarget != 197 || (fixedDegree && (fixedDegree < 7 || fixedDegree > width))) {
        cerr << "z18_gpu_B currently supports TARGET=110 EDGE_TARGET=197 (packCores11)\n";
        return 2;
    }

    int idx[limit]{}, k = 0;
    for (U x = 0; x < limit; ++x) if (popcount(x) == 3) idx[x] = k++;
    for (U x = 0; x < limit; ++x) {
        degreeSet[popcount(x)].set(x);
        for (U f = x; f; f = (f - 1) & x) {
            if (popcount(f) == 4) { fours[x].push_back(f); covers[f].set(x); }
            if (popcount(f) == 3) triples[x].set(idx[f]);
        }
        for (U t = 0; t < limit; ++t) if (!(x & t & ~(x << 1))) ordered[t].set(x);
    }

    gen_tasks(0, target, width, limit - 2, Masks{}.set(), false);
    vector<size_t> taskList;
    if (!taskFile.empty()) {
        ifstream tf(taskFile);
        size_t id;
        while (tf >> id) if (id < tasks.size()) taskList.push_back(id);
        cerr << "loaded " << taskList.size() << " tasks from " << taskFile << endl;
    } else {
        if (!hasTaskRange) { startTask = 0; endTask = tasks.size(); }
        endTask = min(endTask, tasks.size());
        for (size_t i = startTask; i < endTask; ++i) taskList.push_back(i);
    }
    cerr << "Verifier B GPU: width=" << width << " target=" << target << " first=" << fixedDegree
         << " minCol=" << minColumn << " split=" << SPLIT_DEPTH
         << " canon=" << doCanon << " pair7=[" << pair7Min << "," << pair7Max << "]"
         << " tasks=" << taskList.size() << " of " << tasks.size() << " cpuOnly=" << cpuOnly << endl;

    @autoreleasepool {
        id<MTLDevice> dev = cpuOnly ? nil : MTLCreateSystemDefaultDevice();
        id<MTLComputePipelineState> pPak = nil;
        id<MTLCommandQueue> queue = nil;
        if (!cpuOnly) {
            if (!dev) { cerr << "Metal unavailable\n"; return 3; }
            NSError* err = nil;
            NSString* src = [NSString stringWithContentsOfFile:@"solvers/z18_gpu_pack.metal"
                                                      encoding:NSUTF8StringEncoding error:&err];
            id<MTLLibrary> lib = [dev newLibraryWithSource:src options:nil error:&err];
            pPak = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"packCores11"] error:&err];
            queue = [dev newCommandQueue];
            if (!pPak) { cerr << "pipeline error\n"; return 4; }
        }

        GpuBatch* ring[3] = { nullptr, nullptr, nullptr };
        if (!cpuOnly) for (int s = 0; s < 3; ++s) ring[s] = new GpuBatch(dev);
        int fillIdx = 0;
        mutex gpuMtx;
        atomic<long long> gpuPacked{0}, gpuDispatched{0};
        DirectPacker replayDP;

        auto drainSlot = [&](GpuBatch* b) {
            if (!b || !b->cb) return;
            [b->cb waitUntilCompleted];
            b->cb = nil;
            uint32_t cnt = b->count;
            vector<U> tmp;
            for (uint32_t i = 0; i < cnt; ++i) {
                if (b->outs[i] == 1 || b->outs[i] == 2) {
                    uint16_t* r17 = b->cores + size_t(i) * 17;
                    uint16_t nO = b->cnts[i];
                    tmp.assign(b->opts + size_t(i) * MAX_OPT, b->opts + size_t(i) * MAX_OPT + nO);
                    if (replayDP.check(r17, tmp)) {
                        gpuPacked++;
                        if (listCores) {
                            lock_guard<mutex> lk(outMtx);
                            for (int r = 0; r < 17; ++r) cout << r17[r] << (r == 16 ? '\n' : ' ');
                            cout.flush();
                        }
                    }
                }
            }
            b->count = 0;
        };

        auto flushFillLocked = [&]() {
            GpuBatch* b = ring[fillIdx];
            if (!b || b->count == 0) return;
            uint32_t params[1] = {b->count};
            id<MTLCommandBuffer> cb = [queue commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:pPak];
            [enc setBuffer:b->cBuf offset:0 atIndex:0];
            [enc setBuffer:b->oBuf offset:0 atIndex:1];
            [enc setBuffer:b->nBuf offset:0 atIndex:2];
            [enc setBuffer:b->aBuf offset:0 atIndex:3];
            [enc setBuffer:b->rBuf offset:0 atIndex:4];
            [enc setBytes:params length:sizeof(params) atIndex:5];
            [enc dispatchThreads:MTLSizeMake(b->count, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];
            [enc endEncoding];
            [cb commit];
            b->cb = cb;
            gpuDispatched += b->count;
            fillIdx = (fillIdx + 1) % 3;
            drainSlot(ring[fillIdx]);
        };

        auto submitStage = [&](Worker& wk) {
            if (!wk.stageN || cpuOnly) return;
            lock_guard<mutex> lk(gpuMtx);
            for (uint32_t s = 0; s < wk.stageN; ++s) {
                if (ring[fillIdx]->count == BATCH) flushFillLocked();
                GpuBatch* b = ring[fillIdx];
                uint32_t dst = b->count++;
                memcpy(b->cores + size_t(dst) * 17, wk.stageCores[s], 17 * 2);
                uint16_t nO = wk.stageCnts[s];
                memcpy(b->opts + size_t(dst) * MAX_OPT, wk.stageOpts[s], size_t(nO) * 4);
                b->cnts[dst] = nO;
                b->outs[dst] = 3;
            }
            wk.stageN = 0;
        };

        auto wall0 = chrono::steady_clock::now();
        atomic<size_t> nxt{0};
        vector<Worker> ws(nThreads);
        vector<thread> ths;
        for (int t = 0; t < nThreads; ++t) {
            ths.emplace_back([&, t]() {
                auto& wk = ws[t];
                auto finishLeaf = [&](bool hasHighPair) {
                    if (pair7Min >= 0 && !hasHighPair) return;
                    wk.leaves++;
                    wk.columns.clear();
                    wk.choose(17, 0, 0, {}, {}, {});
                    if (wk.columns.empty()) return;
                    wk.live++;
                    uint32_t nO = wk.columns.size();
                    int maxSz = 0; for (U x : wk.columns) maxSz = max(maxSz, popcount(x));
                    if ((maxSz - 10) * 7 < 6) return;
                    if (maxSz - 10 >= 6) {
                        wk.packed++;
                        if (listCores) {
                            lock_guard<mutex> lk(outMtx);
                            for (int r = 0; r < 17; ++r) cout << wk.row[r] << (r == 16 ? '\n' : ' ');
                            cout.flush();
                        }
                        return;
                    }
                    if (cpuOnly || nO > MAX_OPT) {
                        wk.cpuFall++;
                        uint16_t r17[17]; for (int r = 0; r < 17; ++r) r17[r] = uint16_t(wk.row[r]);
                        if (wk.dp.check(r17, wk.columns)) {
                            wk.packed++;
                            if (listCores) {
                                lock_guard<mutex> lk(outMtx);
                                for (int r = 0; r < 17; ++r) cout << wk.row[r] << (r == 16 ? '\n' : ' ');
                                cout.flush();
                            }
                        }
                        return;
                    }
                    wk.gpuSent++;
                    uint32_t s = wk.stageN++;
                    for (int r = 0; r < 17; ++r) wk.stageCores[s][r] = uint16_t(wk.row[r]);
                    memcpy(wk.stageOpts[s], wk.columns.data(), size_t(nO) * 4);
                    wk.stageCnts[s] = uint16_t(nO);
                    if (wk.stageN == STAGE) submitStage(wk);
                };

                function<void(int,int,int,U,const Masks&,bool)> visit = [&](int n, int left, int upper, U ties, const Masks& available, bool hasHighPair) {
                    if (minColumn) {
                        int deficit = 0;
                        for (int j = 0; j < width; ++j) {
                            int needHere = minColumn - wk.columnCounts[j];
                            if (needHere > 17 - n) return;
                            deficit += max(0, needHere);
                        }
                        if (deficit > left) return;
                    }
                    U required = 0;
                    if (minColumn) {
                        for (int j = 0; j < width; ++j)
                            if (minColumn - wk.columnCounts[j] == 17 - n) required |= 1u << j;
                    }
                    if (n == 17) {
                        if (left != 0) return;
                        finishLeaf(hasHighPair);
                        return;
                    }
                    int minRow = target - previous;
                    int high = min(upper, left - (16 - n) * minRow);
                    if (pair7Min >= 0 && !hasHighPair && high < 7) return;
                    for (int d = high; d * (17 - n) >= left; --d) {
                        if (n == 0 && fixedDegree && d != fixedDegree) continue;
                        if (pair7Min >= 0 && !hasHighPair && d < 7) break;
                        Masks choices = degreeSet[d] & available & ordered[ties];
                        for (int wi = 0; wi < MWORDS; ++wi)
                        for (uint64_t bits = choices.w[wi]; bits; bits &= bits - 1) {
                            U x = (wi << 6) + countr_zero(bits);
                            if ((x & required) != required) continue;
                            if (n > 0 && d == upper && x < wk.row[n - 1]) continue;
                            if (d == 7 && pair7Max < 7) {
                                bool bad = false;
                                for (int k = 0; k < n; ++k)
                                    if (popcount(wk.row[k]) == 7 && popcount(wk.row[k] & x) > pair7Max) { bad = true; break; }
                                if (bad) continue;
                            }
                            bool nhp = hasHighPair;
                            if (pair7Min >= 0 && !nhp && d == 7) {
                                for (int k = 0; k < n; ++k)
                                    if (popcount(wk.row[k]) == 7 && popcount(wk.row[k] & x) >= pair7Min) { nhp = true; break; }
                            }
                            Masks future = available;
                            for (int f : fours[x]) if (++wk.used[f] == 2) future.andNot(covers[f]);
                            wk.row[n] = x;
                            if (minColumn)
                                for (U b = x; b; b &= b - 1) ++wk.columnCounts[countr_zero(b)];
                            visit(n + 1, left - d, d, ties & ~(x ^ (x << 1)), future, nhp);
                            if (minColumn)
                                for (U b = x; b; b &= b - 1) --wk.columnCounts[countr_zero(b)];
                            for (int f : fours[x]) wk.used[f]--;
                        }
                    }
                };

                while (true) {
                    size_t pos = nxt.fetch_add(1, memory_order_relaxed);
                    if (pos >= taskList.size()) break;
                    size_t i = taskList[pos];
                    const auto& tk = tasks[i];
                    if (doCanon && !is_canonical(tk.rows)) continue;
                    for (int r = 0; r < SPLIT_DEPTH; ++r) wk.row[r] = tk.rows[r];
                    fill(wk.used, wk.used + limit, 0);
                    for (int r = 0; r < SPLIT_DEPTH; ++r)
                        for (int f : fours[tk.rows[r]]) wk.used[f]++;
                    for (int j = 0; j < width; ++j) wk.columnCounts[j] = tk.colCnt[j];
                    long long l0 = wk.leaves, s0 = wk.live, p0 = wk.packed;
                    visit(SPLIT_DEPTH, tk.left, tk.upper, tk.ties, tk.avail, tk.hasHighPair);
                    if (receipts) {
                        lock_guard<mutex> lk(outMtx);
                        cerr << "done-task\t" << i << "\t" << (wk.leaves - l0)
                             << "\t" << (wk.live - s0) << "\t" << (wk.packed - p0) << endl;
                    }
                }
                submitStage(wk);
            });
        }
        for (auto& th : ths) th.join();
        if (!cpuOnly) {
            lock_guard<mutex> lk(gpuMtx);
            flushFillLocked();
            for (int s = 0; s < 3; ++s) drainSlot(ring[s]);
            for (int s = 0; s < 3; ++s) delete ring[s];
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - wall0).count();
        long long tl = 0, ts = 0, tp = 0, tg = 0, tf = 0;
        for (auto& wk : ws) { tl += wk.leaves; ts += wk.live; tp += wk.packed; tg += wk.gpuSent; tf += wk.cpuFall; }
        tp += gpuPacked.load();
        cerr << "DONE VerifierB-GPU dt=" << dt << "s leaves=" << tl << " rate=" << (tl / dt)
             << " leaves/s supports=" << ts << " gpuSent=" << tg << " cpuFall=" << tf << " packed=" << tp << endl;
        return tp > 0 && !listCores ? 1 : 0;
    }
}
