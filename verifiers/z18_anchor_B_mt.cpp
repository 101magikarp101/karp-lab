// Independent Verifier B (multithreaded, task-split) for Zarankiewicz z(18,18;4,4) cores.
// Preserves verifiers/z18_anchor.cpp's distinct algorithms:
//   - Row pruning via fours[] / used[] / covers[] (NOT Solver A's avoid4/avoid5_7 pools)
//   - Outside-column generation via reverse-order choose(17, 0, 0, ...)
//   - Packing check via direct 4-row intersection compatible(chosen[j] & x)
// Supports:
//   - Compile flags: -DELEVEN (width 11) or default (width 10), -DSPLIT_D=N (default 5)
//   - Runtime flags: --min-column M, --pair7-max P, --pair7-min P,
//                    --canonical, --task-map, --tasks L R, --threads T,
//                    --list-cores, --receipts
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <string>
#include <string_view>
#include <thread>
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
#ifndef SPLIT_D
#define SPLIT_D 5
#endif
constexpr int SPLIT_DEPTH = SPLIT_D;
constexpr int limit = 1 << width;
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
using Triples = bitset<width * (width - 1) * (width - 2) / 6>;

Masks degreeSet[width + 1], covers[limit], ordered[limit];
vector<int> fours[limit];
Triples triples[limit];

int target = 0, fixedDegree = 0, edgeTarget = 197, minColumn = 0;
int pair7Max = width;   // max allowed overlap between any two size-7 rows (when fixedDegree == 7)
int pair7Min = -1;      // if >= 0, require AT LEAST one pair of size-7 rows with overlap >= pair7Min
bool listCores = false, doCanon = false, taskMap = false, receipts = false;
int nThreads = 1;
size_t startTask = 0, endTask = 0;
bool hasTaskRange = false;
mutex outMtx;

bool is_canonical(const array<U, SPLIT_DEPTH>& rows) {
    // Check if rows[0..SPLIT_DEPTH-1] is lexicographically minimal among all
    // equal-size row permutations after sorting columns descending.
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

struct Task {
    array<U, SPLIT_DEPTH> rows{};
    int left = 0, upper = 0;
    U ties = 0;
    Masks avail;
    array<int, width> colCnt{};
    bool hasHighPair = false;
};

struct Worker {
    U row[17]{};
    int used[limit]{};
    int columnCounts[width]{};
    vector<U> columns;
    U chosen[8]{};
    long long live = 0, packed = 0, leaves = 0;
    bool hit = false;

    void choose(int i, U subset, int n, const Triples& once, const Triples& twice, const Triples& thrice) {
        if (n >= 11) columns.push_back(subset);
        while (n + i >= 11 && i > 0) {
            const auto& t = triples[row[--i]];
            if ((t & thrice).none())
                choose(i, subset | (1u << i), n + 1, once | t, twice | (once & t), thrice | (twice & t));
        }
    }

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

    bool visit(int n, int left, int upper, U ties, const Masks& available, bool hasHighPair) {
        if (minColumn) {
            int deficit = 0;
            for (int j = 0; j < width; ++j) {
                int needHere = minColumn - columnCounts[j];
                if (needHere > 17 - n) return false;
                deficit += max(0, needHere);
            }
            if (deficit > left) return false;
        }
        U required = 0;
        if (minColumn) {
            for (int j = 0; j < width; ++j)
                if (minColumn - columnCounts[j] == 17 - n) required |= 1u << j;
        }
        if (n == 17) {
            if (left != 0) return false;
            if (pair7Min >= 0 && !hasHighPair) return false;
            leaves++;
            columns.clear();
            choose(17, 0, 0, {}, {}, {});
            if (columns.empty()) return false;
            live++;
            if (!pack(0, 0, 0)) return false;
            packed++;
            if (listCores) {
                lock_guard<mutex> lk(outMtx);
                for (int i = 0; i < 17; ++i) cout << row[i] << (i == 16 ? '\n' : ' ');
                return false;
            }
            hit = true;
            return true;
        }
        int minRow = target - previous;
        int high = min(upper, left - (16 - n) * minRow);
        if (pair7Min >= 0 && !hasHighPair && high < 7) return false;
        for (int d = high; d * (17 - n) >= left; --d) {
            if (n == 0 && fixedDegree && d != fixedDegree) continue;
            if (pair7Min >= 0 && !hasHighPair && d < 7) break;
            Masks choices = degreeSet[d] & available & ordered[ties];
            for (int wi = 0; wi < MWORDS; ++wi)
            for (uint64_t bits = choices.w[wi]; bits; bits &= bits - 1) {
                U x = (wi << 6) + countr_zero(bits);
                if ((x & required) != required) continue;
                if (n > 0 && d == upper && x < row[n - 1]) continue;
                if (d == 7 && pair7Max < 7) {
                    bool bad = false;
                    for (int k = 0; k < n; ++k)
                        if (popcount(row[k]) == 7 && popcount(row[k] & x) > pair7Max) { bad = true; break; }
                    if (bad) continue;
                }
                bool nhp = hasHighPair;
                if (pair7Min >= 0 && !nhp && d == 7) {
                    for (int k = 0; k < n; ++k)
                        if (popcount(row[k]) == 7 && popcount(row[k] & x) >= pair7Min) { nhp = true; break; }
                }
                Masks future = available;
                for (int f : fours[x]) if (++used[f] == 2) future.andNot(covers[f]);
                row[n] = x;
                if (minColumn)
                    for (U b = x; b; b &= b - 1) ++columnCounts[countr_zero(b)];
                bool stop = visit(n + 1, left - d, d, ties & ~(x ^ (x << 1)), future, nhp);
                if (minColumn)
                    for (U b = x; b; b &= b - 1) --columnCounts[countr_zero(b)];
                for (int f : fours[x]) used[f]--;
                if (stop) return true;
            }
        }
        return false;
    }
};

vector<Task> tasks;
// Optional raw subtree replay. Task indices are local to this prefix.
vector<U> prefixRows;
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
            if (n < int(prefixRows.size()) && x != prefixRows[n]) continue;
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

int main(int argc, char** argv) {
    vector<string_view> pos;
    for (int i = 1; i < argc; ++i) {
        string_view a = argv[i];
        if (a == "--prefix-row") {
            if (++i >= argc || prefixRows.size() >= SPLIT_DEPTH) return 2;
            auto x = stoul(argv[i]);
            if (x >= limit) return 2;
            prefixRows.push_back(U(x));
        }
        else if (a == "--list-cores") listCores = true;
        else if (a == "--canonical") doCanon = true;
        else if (a == "--task-map") taskMap = true;
        else if (a == "--receipts") receipts = true;
        else if (a == "--min-column" && i + 1 < argc) minColumn = stoi(argv[++i]);
        else if (a == "--pair7-max" && i + 1 < argc) pair7Max = stoi(argv[++i]);
        else if (a == "--pair7-min" && i + 1 < argc) pair7Min = stoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) nThreads = max(1, stoi(argv[++i]));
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
    if (target <= previous || target > maxLoad || (fixedDegree && (fixedDegree < 7 || fixedDegree > width)))
        return 2;

    int index[limit]{}, k = 0;
    for (U x = 0; x < limit; ++x) if (popcount(x) == 3) index[x] = k++;
    for (U x = 0; x < limit; ++x) {
        degreeSet[popcount(x)].set(x);
        for (U f = x; f; f = (f - 1) & x) {
            if (popcount(f) == 4) { fours[x].push_back(f); covers[f].set(x); }
            if (popcount(f) == 3) triples[x].set(index[f]);
        }
        for (U t = 0; t < limit; ++t) if (!(x & t & ~(x << 1))) ordered[t].set(x);
    }

    gen_tasks(0, target, width, limit - 2, Masks{}.set(), false);
    if (!prefixRows.empty()) {
        if (doCanon || tasks.empty()) {
            cerr << "prefix replay requires a nonempty raw subtree without --canonical\n";
            return 2;
        }
        cerr << "prefix";
        for (auto x : prefixRows) cerr << ' ' << x;
        cerr << endl;
    }
    if (taskMap) {
        for (size_t i = 0; i < tasks.size(); ++i) {
            if (doCanon && !is_canonical(tasks[i].rows)) continue;
            cout << i;
            for (int r = 0; r < SPLIT_DEPTH; ++r) cout << "\t" << tasks[i].rows[r];
            cout << "\n";
        }
        return 0;
    }
    if (!hasTaskRange) { startTask = 0; endTask = tasks.size(); }
    endTask = min(endTask, tasks.size());
    cerr << "Verifier B: width=" << width << " target=" << target << " first=" << fixedDegree
         << " minCol=" << minColumn << " split=" << SPLIT_DEPTH
         << " canon=" << doCanon << " pair7=[" << pair7Min << "," << pair7Max << "]"
         << " tasks [" << startTask << "," << endTask << ") of " << tasks.size() << endl;

    atomic<size_t> nxt{startTask};
    vector<Worker> ws(nThreads);
    vector<thread> ths;
    for (int t = 0; t < nThreads; ++t) {
        ths.emplace_back([&, t]() {
            auto& wk = ws[t];
            while (true) {
                size_t i = nxt.fetch_add(1, memory_order_relaxed);
                if (i >= endTask) break;
                const auto& tk = tasks[i];
                if (doCanon && !is_canonical(tk.rows)) continue;
                for (int r = 0; r < SPLIT_DEPTH; ++r) wk.row[r] = tk.rows[r];
                fill(wk.used, wk.used + limit, 0);
                for (int r = 0; r < SPLIT_DEPTH; ++r)
                    for (int f : fours[tk.rows[r]]) wk.used[f]++;
                for (int j = 0; j < width; ++j) wk.columnCounts[j] = tk.colCnt[j];
                long long l0 = wk.leaves, s0 = wk.live, p0 = wk.packed;
                wk.visit(SPLIT_DEPTH, tk.left, tk.upper, tk.ties, tk.avail, tk.hasHighPair);
                if (receipts) {
                    lock_guard<mutex> lk(outMtx);
                    cerr << "done-task\t" << i << "\t" << (wk.leaves - l0)
                         << "\t" << (wk.live - s0) << "\t" << (wk.packed - p0) << endl;
                }
            }
        });
    }
    for (auto& th : ths) th.join();

    long long tl = 0, ts = 0, tp = 0;
    for (auto& wk : ws) { tl += wk.leaves; ts += wk.live; tp += wk.packed; }
    cerr << "DONE VerifierB leaves=" << tl << " supports=" << ts << " packed=" << tp << endl;
    return tp > 0 && !listCores ? 1 : 0;
}
