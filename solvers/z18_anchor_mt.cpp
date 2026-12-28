// Multi-threaded weighted outside-column packing, width 10 or compile with -DELEVEN.
// Splits the search tree at depth SPLIT_DEPTH across worker threads, preserving
// exact identical node and support counts as single-threaded solvers/z18_anchor.cpp.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <iostream>
#include <thread>
#include <string_view>
#include <vector>
using namespace std;
using U = unsigned;
#ifdef ELEVEN
constexpr int width = 11, maxLoad = 112, previous = 106;
#else
constexpr int width = 10, maxLoad = 105, previous = 100;
#endif
constexpr int limit = 1 << width;
constexpr int words = width == 10 ? 4 : 8;
constexpr int SPLIT_DEPTH = 4;
using Set = array<unsigned long long, words>;
using Pool = array<Set, width + 1>;
vector<U> masks[width + 1];
Pool avoid4[limit], canon[limit];
int need, first, floorRow;
bool listCores;

struct Task {
    U rows[SPLIT_DEPTH];
    int weight, high, start;
    U ties;
    Pool pool;
};

struct Worker {
    U rows[17], cols[width], blocked[17][17][17];
    vector<U> options;
    long long nodes[18]{}, passed = 0, packed = 0;

    bool pack(int n, int left, int slots) {
        if (left <= 0) return true;
        if (!slots) return false;
        for (int i = n - 1; i >= 0; i--) {
            int gain = popcount(options[i]) - 10;
            if (gain * slots < left) break;
            if (gain >= left) return true;

            vector<U> save;
            for (int j = 0; j <= i; j++) {
                U common = options[i] & options[j];
                bool ok = true;
                for (int a = 1; a < width && ok; a++)
                    for (int b = 0; b < a; b++)
                        if (popcount(common & cols[a] & cols[b]) >= 4) { ok = false; break; }
                if (ok) save.push_back(options[j]);
            }
            int end = save.size();
            options.swap(save);
            bool found = pack(end, left - gain, slots - 1);
            options.swap(save);
            if (found) return true;
        }
        return false;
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

    bool complete() {
        fill(cols, cols + width, 0);
        for (int i = 0; i < 17; i++)
            for (int j = 0; j < width; j++) cols[j] |= (rows[i] >> j & 1) << i;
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
        if (options.empty()) return false;
        passed++;
        sort(options.begin(), options.end(), [](U a, U b) { return popcount(a) < popcount(b); });
        return pack(options.size(), need, 18 - width);
    }

    bool visit(int n, int weight, int high, int start, U ties, const Pool& pool,
               atomic<bool>& stop) {
        if (stop.load(memory_order_relaxed)) return false;
        ++nodes[n];
        if (n == 17) {
            if (!complete()) return false;
            if (!listCores) return true;
            ++packed;
            for (int i = 0; i < 17; ++i) cout << rows[i] << (i == 16 ? '\n' : ' ');
            return false;
        }
        int left = 17 - n, low = (weight + left - 1) / left;
        high = min(high, weight - floorRow * (left - 1));
        if (!n && first) high = min(high, first), low = max(low, first);
        for (int d = high; d >= low; d--) {
            int begin = n && d == popcount(rows[n - 1]) ? start : 0;
            for (int w = begin / 64; w < words; w++) {
                auto bits = pool[d][w] & canon[ties][d][w];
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
                    if (visit(n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), next, stop))
                        return true;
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
    listCores = argc > 1 && string_view(argv[argc - 1]) == "--list-cores";
    if (listCores) --argc;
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
        for (U t = 0; t < limit; t++) {
            if (popcount(t & m) < 4) avoid4[t][d][k / 64] |= 1ULL << (k % 64);
            if (!(t & m & ~(m << 1))) canon[t][d][k / 64] |= 1ULL << (k % 64);
        }
    }
    collect(0, target, width, 0, limit - 2, avoid4[0]);
    atomic<size_t> nextTask{0};
    atomic<bool> found{false};
    vector<Worker> workers(nthreads);
    vector<thread> pool;
    U witness[17]{};
    atomic<int> winner{-1};
    for (int t = 0; t < nthreads; t++) {
        pool.emplace_back([&, t]() {
            auto& wk = workers[t];
            while (!found.load(memory_order_relaxed)) {
                size_t idx = nextTask.fetch_add(1, memory_order_relaxed);
                if (idx >= tasks.size()) break;
                const auto& tk = tasks[idx];
                copy(tk.rows, tk.rows + SPLIT_DEPTH, wk.rows);
                if (wk.visit(SPLIT_DEPTH, tk.weight, tk.high, tk.start, tk.ties, tk.pool, found)) {
                    if (!found.exchange(true)) {
                        copy(wk.rows, wk.rows + 17, witness);
                        winner.store(t);
                    }
                    break;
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
