#include <bitset>
// Multi-threaded weighted outside-column packing, width 10 or compile with -DELEVEN.
// Splits the search tree at depth SPLIT_DEPTH across worker threads, preserving
// exact identical node and support counts as single-threaded solvers/z18_anchor.cpp.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <iostream>
#include <mutex>
#include <thread>
#include <string_view>
#include <vector>
using namespace std;
using U = unsigned;
#if defined(TWELVE)
constexpr int width = 12, maxLoad = 119, previous = 114;
#elif defined(ELEVEN)
constexpr int width = 11, maxLoad = 112, previous = 106;
#else
constexpr int width = 10, maxLoad = 105, previous = 100;
#endif
constexpr int limit = 1 << width;
constexpr int words = width == 10 ? 4 : width == 11 ? 8 : 15;
#ifndef ANCHOR_SPLIT_DEPTH
#define ANCHOR_SPLIT_DEPTH 4
#endif
constexpr int SPLIT_DEPTH = ANCHOR_SPLIT_DEPTH;
static_assert(SPLIT_DEPTH >= 4 && SPLIT_DEPTH <= 6);
using Set = array<unsigned long long, words>;
using Pool = array<Set, width + 1>;
vector<U> masks[width + 1];
Pool avoid4[limit], canon[limit], containing[limit];
int need, first, floorRow, minColumn;
bool listCores;

struct Task {
    U rows[SPLIT_DEPTH];
    int weight, high, start;
    U ties;
    Pool pool;
};

// A globally least completion cannot have a smaller reordered
// prefix. Try every permutation of its equal-size prefix rows,
// ordering columns by their histories to give the least masks for
// that row order. The task indices themselves stay unchanged.
bool canonical(const U* rows) {
    array<int, SPLIT_DEPTH> order, sizes;
    for (int i = 0; i < SPLIT_DEPTH; ++i) {
        order[i] = i;
        sizes[i] = popcount(rows[i]);
    }
    while (next_permutation(order.begin(), order.end())) {
        bool sameSizes = true;
        for (int i = 0; i < SPLIT_DEPTH; ++i)
            sameSizes &= sizes[i] == sizes[order[i]];
        if (!sameSizes) continue;
        U columns[width]{};
        for (int i : order)
            for (int j = 0; j < width; ++j)
                columns[j] = (columns[j] << 1) | ((rows[i] >> j) & 1);
        sort(columns, columns+width, greater<U>());
        U reordered[SPLIT_DEPTH]{};
        for (int i = 0; i < SPLIT_DEPTH; ++i)
            for (int j = 0; j < width; ++j)
                reordered[i] |= ((columns[j] >> (SPLIT_DEPTH - 1 - i)) & 1) << j;
        if (lexicographical_compare(reordered, reordered + SPLIT_DEPTH, rows, rows + SPLIT_DEPTH))
            return false;
    }
    return true;
}

#if !defined(TWELVE) && !defined(ROW_INTERSECTIONS)
#ifdef ELEVEN
using Triples = std::bitset<165>;
#else
using Triples = __uint128_t;
#endif
Triples triples[limit];
#endif

struct Worker {
    U rows[17], cols[width], blocked[17][17][17];
    std::array<int, width> columns{};
    vector<U> options;
    long long nodes[18]{}, passed = 0, packed = 0;

    static constexpr int MAXB = 1024;
    static constexpr int MW = MAXB / 64;
    uint64_t adj[MAXB][MW];
    uint8_t gains[MAXB];
    int curN = 0, curW = 0;
    U pairMasks[width*(width-1)/2];
    int nPairs = 0;

    inline bool packBit(const uint64_t* cand, int maxW, int left, int slots) {
        if (left <= 0) return true;
        if (!slots) return false;
        for (int w = maxW; w >= 0; w--) {
            uint64_t word = cand[w];
            while (word) {
                int b = 63 - countl_zero(word);
                int i = (w << 6) + b;
                int g = gains[i];
                if (g * slots < left) return false;
                if (g >= left) return true;
                word ^= 1ULL << b;
                if (slots == 1) continue;
                uint64_t next[MW];
                int ncand = 0;
                uint64_t maskHi = (b == 63) ? ~0ULL : ((1ULL << (b + 1)) - 1);
                for (int k = 0; k < w; k++) {
                    uint64_t v = cand[k] & adj[i][k];
                    next[k] = v;
                    ncand += popcount(v);
                }
                uint64_t vw = cand[w] & maskHi & adj[i][w];
                next[w] = vw;
                ncand += popcount(vw);
                if (!ncand) continue;
                if (g * (slots - 1) < left - g || (g == 1 && ncand < left - 1)) continue;
                if (packBit(next, w, left - g, slots - 1)) return true;
            }
        }
        return false;
    }

    inline bool packBit1(uint64_t cand, int left, int slots) {
        if (left <= 0) return true;
        if (!slots) return false;
        while (cand) {
            int i = 63 - countl_zero(cand);
            int g = gains[i];
            if (g * slots < left) return false;
            if (g >= left) return true;
            cand ^= 1ULL << i;
            if (slots == 1) continue;
            uint64_t maskHi = (i == 63) ? ~0ULL : ((1ULL << (i + 1)) - 1);
            uint64_t next = (cand | (1ULL << i)) & maskHi & adj[i][0];
            if (!next) continue;
            if (g * (slots - 1) < left - g || (g == 1 && popcount(next) < left - 1)) continue;
            if (packBit1(next, left - g, slots - 1)) return true;
        }
        return false;
    }

    inline bool isCompatSlow(U a, U b) const {
        U common = a & b;
        if (popcount(common) < 4) return true;
        int bad = 0;
        for (int p = 0; p < nPairs; p++) bad |= (popcount(common & pairMasks[p]) >= 4);
        return !bad;
    }

    bool packSlow(int n, int left, int slots) {
        if (left <= 0) return true;
        if (!slots) return false;
        for (int i = n - 1; i >= 0; i--) {
            int gain = popcount(options[i]) - 10;
            if (gain * slots < left) break;
            if (gain >= left) return true;
            vector<U> save;
            for (int j = 0; j <= i; j++)
                if (isCompatSlow(options[i], options[j])) save.push_back(options[j]);
            int end = save.size();
            options.swap(save);
            bool found = packSlow(end, left - gain, slots - 1);
            options.swap(save);
            if (found) return true;
        }
        return false;
    }

    bool pack(int n, int left, int slots) {
        if (n > MAXB) {
            nPairs = 0;
            for (int a = 1; a < width; a++)
                for (int b = 0; b < a; b++) {
                    U pm = cols[a] & cols[b];
                    if (popcount(pm) >= 4) pairMasks[nPairs++] = pm;
                }
            return packSlow(n, left, slots);
        }
        curN = n;
        curW = (n + 63) >> 6;
        uint64_t inRow[17][MW];
        for (int r = 0; r < 17; r++)
            for (int w = 0; w < curW; w++) inRow[r][w] = 0;
        for (int i = 0; i < n; i++) {
            U oi = options[i];
            gains[i] = uint8_t(popcount(oi) - 10);
            int iw = i >> 6;
            uint64_t bit = 1ULL << (i & 63);
            for (U x = oi; x; x &= x - 1) inRow[countr_zero(x)][iw] |= bit;
        }
        uint64_t allMask[MW]{};
        for (int w = 0; w < curW - 1; w++) allMask[w] = ~0ULL;
        int rem = n & 63;
        allMask[curW - 1] = rem ? ((1ULL << rem) - 1) : ~0ULL;
        for (int i = 0; i < n; i++)
            for (int w = 0; w < curW; w++) adj[i][w] = allMask[w];

        for (int a = 1; a < width; a++)
            for (int b = 0; b < a; b++) {
                U pm = cols[a] & cols[b];
                if (popcount(pm) < 4) continue;
                int idx[17], len = 0;
                for (U x = pm; x; x &= x - 1) idx[len++] = countr_zero(x);
                for (int i0 = 0; i0 < len; i0++) {
                    int ra = idx[i0];
                    for (int i1 = i0 + 1; i1 < len; i1++) {
                        int rb = idx[i1];
                        uint64_t ab[MW];
                        bool anyAB = false;
                        for (int w = 0; w < curW; w++) { ab[w] = inRow[ra][w] & inRow[rb][w]; anyAB |= (ab[w] != 0); }
                        if (!anyAB) continue;
                        for (int i2 = i1 + 1; i2 < len; i2++) {
                            int rc = idx[i2];
                            uint64_t abc[MW];
                            bool anyABC = false;
                            for (int w = 0; w < curW; w++) { abc[w] = ab[w] & inRow[rc][w]; anyABC |= (abc[w] != 0); }
                            if (!anyABC) continue;
                            for (int i3 = i2 + 1; i3 < len; i3++) {
                                int rd = idx[i3];
                                uint64_t q[MW], nq[MW];
                                bool anyQ = false;
                                for (int w = 0; w < curW; w++) { q[w] = abc[w] & inRow[rd][w]; nq[w] = ~q[w]; anyQ |= (q[w] != 0); }
                                if (!anyQ) continue;
                                for (int w = 0; w < curW; w++) {
                                    for (uint64_t bits = q[w]; bits; bits &= bits - 1) {
                                        int i = (w << 6) + countr_zero(bits);
                                        for (int k = 0; k < curW; k++) adj[i][k] &= nq[k];
                                    }
                                }
                            }
                        }
                    }
                }
            }
        if (curW == 1) return packBit1(allMask[0], left, slots);
        return packBit(allMask, curW - 1, left, slots);
    }

    void supports(U selected, U pool, int size) {
        if (size >= 11) options.push_back(selected);
        while (pool && size + popcount(pool) >= 11) {
            int i = countr_zero(pool);
            pool &= pool - 1;
            U next = pool;
            for (U a = selected; a; a &= a - 1)
                for (U b = a & (a - 1); b; b &= b - 1)
                    next &= ~blocked[countr_zero(a)][countr_zero(b)][i];
            if (size + 1 + popcount(next) >= 11) supports(selected | (1u << i), next, size + 1);
        }
    }

#if !defined(TWELVE) && !defined(ROW_INTERSECTIONS)
    // One bit per triple (120 at width ten, 165 at eleven).
    Triples on[18]{},tw[18]{},th[18]{},four[18]{};
    void selectRows(int i, U mask, int n, Triples one, Triples two, Triples three) {
        if (n >= 11) options.push_back(mask);
        while (i && n+i >= 11) {
            // Every remaining row is forced. Combine the prefix counts
            // with the chosen rows, rejecting totals of four or more.
            if (n+i == 11) {
                if ((four[i] | (on[i]&three) | (tw[i]&two) | (th[i]&one))==Triples{})
                    options.push_back(mask | ((1u<<i)-1));
                break;
            }
            Triples t = triples[rows[--i]];
            if ((t & three)==Triples{})
                selectRows(i, mask | (1u << i), n+1, one | t, two | (one & t), three | (two & t));
        }
    }
#endif

    bool complete() {
        fill(cols, cols + width, 0);
        for (int i = 0; i < 17; i++)
            for (int j = 0; j < width; j++) cols[j] |= (rows[i] >> j & 1) << i;
#if !defined(TWELVE) && !defined(ROW_INTERSECTIONS)
        options.clear();
        for(int i=0;i<11;i++) {
            auto t=triples[rows[i]];
            on[i+1]=on[i]|t; tw[i+1]=tw[i]|(on[i]&t);
            th[i+1]=th[i]|(tw[i]&t); four[i+1]=four[i]|(th[i]&t);
        }
        selectRows(17, 0, 0, 0, 0, 0);
#else
        for (int i = 0; i < 17; i++) {
            for (int j = i + 1; j < 17; j++) {
                U ij = rows[i] & rows[j];
                if (popcount(ij) < 3) {
                    for (int k = j + 1; k < 17; k++) blocked[i][j][k] = 0;
                    continue;
                }
                for (int k = j + 1; k < 17; k++) {
                    U m = ij & rows[k];
                    blocked[i][j][k] = 0;
                    if (popcount(m) == 3) {
                        U common = 131071;
                        for (U x = m; x; x &= x - 1) common &= cols[countr_zero(x)];
                        blocked[i][j][k] = common;
                    }
                }
            }
        }
        options.clear();
        supports(0, 131071, 0);
#endif
        if (options.empty()) return false;
        passed++;
        int maxSz = 0;
        for (U x : options) { int sz = popcount(x); if (sz > maxSz) maxSz = sz; }
        int maxGain = maxSz - 10;
        if (maxGain * (18 - width) < need) return false;
        if (maxGain >= need) return true;
        sort(options.begin(), options.end(), [](U a, U b) { return popcount(a) < popcount(b); });
        return pack(options.size(), need, 18 - width);
    }

    bool visit(int n, int weight, int high, int start, U ties, const Pool& pool,
               atomic<bool>& stop) {
        if (stop.load(memory_order_relaxed)) return false;
        ++nodes[n];
        U required = 0;
        if (minColumn) {
            int deficit = 0;
            for (int j = 0; j < width; ++j) {
                int needHere = minColumn - columns[j];
                if (needHere > 17 - n) return false;
                if (needHere == 17 - n) required |= 1u << j;
                deficit += std::max(0, needHere);
            }
            if (deficit > weight) return false;
        }
        if (n == 17) {
            if (!complete()) return false;
            if (!listCores) return true;
            ++packed;
            for (int i = 0; i < 17; ++i) cout << rows[i] << (i == 16 ? '\n' : ' ');
            cout.flush();
            return false;
        }
        int left = 17 - n, low = (weight + left - 1) / left;
        high = min(high, weight - floorRow * (left - 1));
        if (!n && first) high = min(high, first), low = max(low, first);
        for (int d = high; d >= low; d--) {
            int begin = n && d == popcount(rows[n - 1]) ? start : 0;
            for (int w = begin / 64; w < words; w++) {
                auto bits = pool[d][w] & canon[ties][d][w];
                if (required) bits &= containing[required][d][w];
                if (w == begin / 64) bits &= ~0ULL << (begin % 64);
                for (; bits; bits &= bits - 1) {
                    int k = w * 64 + countr_zero(bits);
                    U m = masks[d][k];
                    rows[n] = m;
                    Pool next;
                    int upper = min(d, weight - d - floorRow * (left - 2));
                    for (int v = floorRow; v <= upper; v++) next[v] = pool[v];
                    for (int i = 0; i < n; i++) {
                        U common = m & rows[i];
                        if (popcount(common) < 4) continue;
                        for (int v = floorRow; v <= upper; v++)
                            for (int j = 0; j < words; j++) next[v][j] &= avoid4[common][v][j];
                    }
                    if (minColumn)
                        for (U b = m; b; b &= b - 1) ++columns[countr_zero(b)];
                    if (visit(n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), next, stop))
                        return true;
                    if (minColumn)
                        for (U b = m; b; b &= b - 1) --columns[countr_zero(b)];
                }
            }
        }
        return false;
    }
};

long long prefixNodes[18]{};
vector<Task> tasks;
U prefixRows[SPLIT_DEPTH];

void collect(int n, int weight, int high, int start, U ties, const Pool& pool) {
    if (n == SPLIT_DEPTH) {
        Task t;
        copy(prefixRows, prefixRows + SPLIT_DEPTH, t.rows);
        t.weight = weight; t.high = high; t.start = start; t.ties = ties; t.pool = pool;
        tasks.push_back(t);
        return;
    }
    ++prefixNodes[n];
    int left = 17 - n, low = (weight + left - 1) / left;
    high = min(high, weight - floorRow * (left - 1));
    if (!n && first) high = min(high, first), low = max(low, first);
    for (int d = high; d >= low; d--) {
        int begin = n && d == popcount(prefixRows[n - 1]) ? start : 0;
        for (int w = begin / 64; w < words; w++) {
            auto bits = pool[d][w] & canon[ties][d][w];
            if (w == begin / 64) bits &= ~0ULL << (begin % 64);
            for (; bits; bits &= bits - 1) {
                int k = w * 64 + countr_zero(bits);
                U m = masks[d][k];
                prefixRows[n] = m;
                Pool next;
                int upper = min(d, weight - d - floorRow * (left - 2));
                for (int v = floorRow; v <= upper; v++) next[v] = pool[v];
                for (int i = 0; i < n; i++) {
                    U common = m & prefixRows[i];
                    if (popcount(common) < 4) continue;
                    for (int v = floorRow; v <= upper; v++)
                        for (int j = 0; j < words; j++) next[v][j] &= avoid4[common][v][j];
                }
                collect(n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), next);
            }
        }
    }
}

int main(int argc, char** argv) {
#if !defined(TWELVE) && !defined(ROW_INTERSECTIONS)
    int idx = 0;
    for (U t=0; t<limit; ++t) if (popcount(t)==3) {
        for (U m=t; m<limit; ++m) if ((m&t)==t) triples[m] |= Triples(1)<<idx;
        ++idx;
    }
#endif
    std::size_t startTask = 0, endTask = 0;
    bool range = false, mapTasks = false, reduce = false, receipts = false;
    while (argc > 3) {
        std::string_view last = argv[argc - 1];
        if (last == "--receipts") {
            receipts = true;
            --argc;
        } else if (last == "--task-map") {
            mapTasks = true;
            --argc;
        } else if (last == "--canonical") {
            reduce = true;
            --argc;
        } else if (last == "--list-cores") {
            listCores = true;
            --argc;
        } else if (argc >= 5 && std::string_view(argv[argc - 2]) == "--min-column") {
            minColumn = stoi(argv[argc - 1]);
            if (minColumn < 0 || minColumn > 17) return 2;
            argc -= 2;
        } else if (argc >= 6 && std::string_view(argv[argc - 3]) == "--tasks") {
            startTask = stoull(argv[argc - 2]);
            endTask = stoull(argv[argc - 1]);
            range = true;
            argc -= 3;
        } else break;
    }
    if (argc < 3 || argc > 5) return 2;
    int target = stoi(argv[1]);
    first = stoi(argv[2]);
    int nthreads = argc >= 4 ? stoi(argv[3]) : int(thread::hardware_concurrency());
    int edgeTarget = argc >= 5 ? stoi(argv[4]) : 199;
    if ((target <= previous || target > maxLoad) || (first && (first < 7 || first > width)))
        return 2;
    if (nthreads < 1) nthreads = 1;
    if (listCores && nthreads != 1) return 2;
    floorRow = width == 10 ? std::min(4, target - previous) : target - previous;
    need = (edgeTarget - 180) + 9 * width - target;
    for (U m = 0; m < limit; m++) {
        int d = popcount(m);
        if (d < floorRow) continue;
        int k = masks[d].size();
        masks[d].push_back(m);
        if (minColumn)
            for (U subset = m; subset; subset = (subset - 1) & m)
                containing[subset][d][k / 64] |= 1ULL << (k % 64);
        for (U t = 0; t < limit; t++) {
            if (popcount(t & m) < 4) avoid4[t][d][k / 64] |= 1ULL << (k % 64);
            if (!(t & m & ~(m << 1))) canon[t][d][k / 64] |= 1ULL << (k % 64);
        }
    }
    collect(0, target, width, 0, limit - 2, avoid4[0]);
    if (!range) endTask = tasks.size();
    if (startTask > endTask || endTask > tasks.size()) return 2;
    if (mapTasks) {
        for (std::size_t i = startTask; i < endTask; ++i) {
            const auto& task = tasks[i];
            if (reduce && !canonical(task.rows)) continue;
            cout << i;
            for (U row : task.rows) cout << '\t' << row;
            cout << '\n';
        }
        return 0;
    }
    if (range || receipts) cerr << "tasks [" << startTask << ',' << endTask << ") of " << tasks.size() << endl;
    atomic<size_t> nextTask{startTask};
    atomic<bool> found{false};
    vector<Worker> workers(nthreads);
    vector<thread> pool;
    U witness[17]{};
    atomic<int> winner{-1};
    mutex receiptMutex;
    for (int t = 0; t < nthreads; t++) {
        pool.emplace_back([&, t]() {
            auto& wk = workers[t];
            while (!found.load(memory_order_relaxed)) {
                size_t idx = nextTask.fetch_add(1, memory_order_relaxed);
                if (idx >= endTask) break;
                const auto& tk = tasks[idx];
                if (reduce && !canonical(tk.rows)) continue;
                copy(tk.rows, tk.rows + SPLIT_DEPTH, wk.rows);
                if (minColumn) {
                    wk.columns.fill(0);
                    for (U row : tk.rows)
                        for (U bits = row; bits; bits &= bits - 1)
                            ++wk.columns[countr_zero(bits)];
                }
                long long leaves = wk.nodes[17], supports = wk.passed, packed = wk.packed;
                if (wk.visit(SPLIT_DEPTH, tk.weight, tk.high, tk.start, tk.ties, tk.pool, found)) {
                    if (!found.exchange(true)) {
                        copy(wk.rows, wk.rows + 17, witness);
                        winner.store(t);
                    }
                    break;
                }
                if (receipts && !found.load(memory_order_relaxed)) {
                    lock_guard lock(receiptMutex);
                    cerr << "done-task\t" << idx << '\t' << wk.nodes[17] - leaves
                         << '\t' << wk.passed - supports << '\t' << wk.packed - packed << endl;
                }
            }
        });
    }
    for (auto& th : pool) th.join();
    long long totalNodes[18]{}, totalPassed = 0;
    for (int i = 0; i < 18; i++) totalNodes[i] = prefixNodes[i];
    for (const auto& wk : workers) {
        totalPassed += wk.passed;
        for (int i = 0; i < 18; i++) totalNodes[i] += wk.nodes[i];
    }
    if (found) for (auto m : witness) cout << m << " ";
    auto& report = listCores ? cerr : cout;
    if (listCores) report << workers.front().packed << " packing survivors | ";
    report << target << " first " << first << (listCores ? " enumerated" : found ? " possible" : " excluded")
         << " supports " << totalPassed << " |";
    for (auto v : totalNodes) report << " " << v;
    report << endl;
}
