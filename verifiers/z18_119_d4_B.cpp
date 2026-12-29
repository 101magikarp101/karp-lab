// Independent Verifier B for E=198 deg-12 load-119 cores (col sizes in {9,10,11}, c9-c11=1)
// with exact row sizes in [4, firstRow].
// Distinct from Solver A (solvers/z18_119_d4.cpp):
// - Reverse mask order (descending bitmasks 4095..0)
// - Independent direct K_{4,4}-free support & packing check (badTriples / pairMask, no blocked[][][]).
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <stdexcept>
#include <string_view>
#include <thread>
#include <vector>
using namespace std;
using U = unsigned;
#ifndef REQUIRED_EXCESS
#define REQUIRED_EXCESS 7
#endif
constexpr int requiredExcess = REQUIRED_EXCESS;
static_assert(requiredExcess == 6 || requiredExcess == 7);

constexpr int WIDTH = 12, LIMIT = 1 << WIDTH, W = 15, SPLIT_DEPTH = 4;
using Set = array<uint64_t, W>;
using Pool = array<Set, 13>;

vector<U> masks[13];
int wordsD[13];
Pool avoid4[LIMIT], canon[LIMIT], takeM[12], omitM[12];
int firstRow;

inline void setBit(Set& s, int k) { s[k >> 6] |= 1ULL << (k & 63); }
inline void andEq(Set& a, const Set& b, int nw) { for (int w = 0; w < nw; w++) a[w] &= b[w]; }

static bool canPackOutside(const U rows[17], long long& colOk, long long& hasSup, long long& has12) {
    U cols[12]{};
    int c9 = 0, c11 = 0;
    for (int j = 0; j < 12; j++) {
        int s = 0;
        for (int i = 0; i < 17; i++) if (rows[i] >> j & 1) { cols[j] |= 1u << i; s++; }
        if (s < 9 || s > 11) return false;
        if (s == 9) c9++;
        if (s == 11) c11++;
    }
    if (c9 - c11 != 1) return false;
    colOk++;
    vector<U> badTriples;
    badTriples.reserve(220);
    for (int a = 0; a < 12; a++)
        for (int b = a + 1; b < 12; b++) {
            U ab = cols[a] & cols[b];
            if (popcount(ab) < 4) continue;
            for (int c = b + 1; c < 12; c++) {
                U abc = ab & cols[c];
                if (popcount(abc) >= 4) badTriples.push_back(abc);
            }
        }
    vector<U> sups;
    auto genSup = [&](auto& self, int idx, U cur, int sz) -> void {
        if (sz >= 11) sups.push_back(cur);
        if (sz == 12) return;
        if (sz + (17 - idx) < 11) return;
        for (int i = idx; i < 17; i++) {
            if (sz + (17 - i) < 11) break;
            U nxt = cur | (1u << i);
            bool ok = true;
            for (U bt : badTriples) if (popcount(nxt & bt) >= 4) { ok = false; break; }
            if (ok) self(self, i + 1, nxt, sz + 1);
        }
    };
    genSup(genSup, 0, 0u, 0);
    if (sups.empty()) return false;
    hasSup++;
    sort(sups.begin(), sups.end(), [](U x, U y) { return popcount(x) < popcount(y); });
    if (popcount(sups.back()) == 12) ++has12;
    else if (requiredExcess == 7) return false;
    U pairMask[66]; int np = 0;
    for (int a = 0; a < 12; a++)
        for (int b = a + 1; b < 12; b++) {
            U ab = cols[a] & cols[b];
            if (popcount(ab) >= 4) pairMask[np++] = ab;
        }
    auto pack = [&](auto& self, const vector<U>& cand, int left, int slots) -> bool {
        if (left <= 0) return true;
        if (!slots) return false;
        for (int i = (int)cand.size() - 1; i >= 0; i--) {
            int gain = popcount(cand[i]) - 10;
            if (gain * slots < left) break;
            if (gain >= left) return true;
            vector<U> nxt;
            for (int j = 0; j <= i; j++) {
                U common = cand[i] & cand[j];
                bool ok = true;
                for (int p = 0; p < np; p++)
                    if (popcount(common & pairMask[p]) >= 4) { ok = false; break; }
                if (ok) nxt.push_back(cand[j]);
            }
            if (self(self, nxt, left - gain, slots - 1)) return true;
        }
        return false;
    };
    return pack(pack, sups, requiredExcess, 6);
}

struct Task { U rows[SPLIT_DEPTH]; int weight, high, start; U ties; Pool pool; int colCnt[12]; };
vector<Task> tasks;
U pRows[SPLIT_DEPTH];
int pCol[12]{};

void collect(int n, int weight, int high, int start, U ties, Pool pool) {
    if (n == SPLIT_DEPTH) {
        Task t;
        copy(pRows, pRows + SPLIT_DEPTH, t.rows);
        copy(pCol, pCol + 12, t.colCnt);
        t.weight = weight; t.high = high; t.start = start; t.ties = ties; t.pool = pool;
        tasks.push_back(t); return;
    }
    int left = 17 - n, low = (weight + left - 1) / left;
    high = min(high, weight - 4 * (left - 1));
    if (!n && firstRow) high = min(high, firstRow), low = max(low, firstRow);
    if (low > high || high < 4) return;
    for (int d = high; d >= low; d--) {
        int begin = (n && d == popcount(pRows[n - 1])) ? start : 0;
        int nw = wordsD[d], sw = begin >> 6;
        for (int w = sw; w < nw; w++) {
            uint64_t b = pool[d][w] & canon[ties][d][w];
            if (w == sw && (begin & 63)) b &= ~((1ULL << (begin & 63)) - 1);
            for (; b; b &= b - 1) {
                int k = (w << 6) + countr_zero(b);
                U m = masks[d][k];
                pRows[n] = m;
                for (int j = 0; j < 12; j++) pCol[j] += (m >> j & 1);
                Pool next;
                int upper = min(d, weight - d - 4 * (left - 2));
                for (int v = 4; v <= upper; v++) next[v] = pool[v];
                for (int i = 0; i < n; i++) {
                    U common = m & pRows[i];
                    if (popcount(common) < 4) continue;
                    for (int v = 4; v <= upper; v++) andEq(next[v], avoid4[common][v], wordsD[v]);
                }
                collect(n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), next);
                for (int j = 0; j < 12; j++) pCol[j] -= (m >> j & 1);
            }
        }
    }
}

static int checkSavedCores() {
    int id;
    while (cin >> id) {
        U rows[17]{};
        int weight = 0;
        for (U& row : rows) {
            if (!(cin >> row) || row >= LIMIT || popcount(row) < 4 || popcount(row) > 8)
                throw invalid_argument("invalid load-119 row");
            weight += popcount(row);
        }
        if (weight != 119) throw invalid_argument("invalid load-119 weight");
        for (int i = 2; i < 17; ++i)
            for (int j = 1; j < i; ++j)
                for (int k = 0; k < j; ++k)
                    if (popcount(rows[i] & rows[j] & rows[k]) >= 4)
                        throw invalid_argument("forbidden rectangle through the anchor");
        long long colOk = 0, hasSupport = 0, hasTwelve = 0;
        bool packed = canPackOutside(rows, colOk, hasSupport, hasTwelve);
        if (!colOk) throw invalid_argument("invalid load-119 column degrees");
        cout << id << '\t' << hasSupport << '\t' << hasTwelve << '\t' << packed << '\n';
        if (packed) return 1;
    }
    if (!cin.eof()) throw invalid_argument("invalid core index");
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 2 && string_view(argv[1]) == "--cores") return checkSavedCores();
    firstRow = argc > 1 ? stoi(argv[1]) : 9;
    int nt = argc > 2 ? stoi(argv[2]) : 10;
    if (argc > 5 || nt < 1 || firstRow < 0 || firstRow > 12)
        throw invalid_argument("usage: check119 first threads [begin [end]]");
    // REVERSE ORDER (4095 down to 0) distinct from Solver A!
    for (int m = LIMIT - 1; m >= 0; m--) {
        int d = popcount((U)m);
        if (d < 4) continue;
        int k = masks[d].size();
        masks[d].push_back((U)m);
        for (U t = 0; t < LIMIT; t++) {
            if (popcount(t & (U)m) < 4) setBit(avoid4[t][d], k);
            if (!(t & ~(U)m & ((U)m << 1))) setBit(canon[t][d], k);
        }
        for (int j = 0; j < 12; j++) setBit(((U)m >> j & 1) ? takeM[j][d] : omitM[j][d], k);
    }
    for (int d = 4; d <= 12; d++) wordsD[d] = (masks[d].size() + 63) >> 6;
    collect(0, 119, 12, 0, LIMIT - 2, avoid4[0]);
    size_t begin = argc > 3 ? stoull(argv[3]) : 0;
    size_t end = argc > 4 ? stoull(argv[4]) : tasks.size();
    if (begin >= end || end > tasks.size()) throw invalid_argument("invalid task range");
    cerr << "Verifier B tasks [" << begin << ',' << end << ") of " << tasks.size() << endl;
    atomic<size_t> nextTask{begin}, done{0};
    atomic<bool> found{false};
    mutex receiptLock;
    vector<long long> leaves(nt, 0), colOk(nt, 0), hasSup(nt, 0), has12(nt, 0);
    vector<thread> pool;
    for (int t = 0; t < nt; t++) {
        pool.emplace_back([&, t]() {
            U rows[17]; int colCnt[12];
            auto visit = [&](auto& self, int n, int weight, int high, int start, U ties, Pool pl) -> bool {
                if (found.load(memory_order_relaxed)) return false;
                if (n == 17) { leaves[t]++; return canPackOutside(rows, colOk[t], hasSup[t], has12[t]); }
                int left = 17 - n, deficit = 0;
                int low = (weight + left - 1) / left;
                high = min(high, weight - 4 * (left - 1));
                if (!n && firstRow) high = min(high, firstRow), low = max(low, firstRow);
                if (low > high || high < 4) return false;
                for (int j = 0; j < 12; j++) {
                    if (colCnt[j] > 11 || colCnt[j] + left < 9) return false;
                    if (colCnt[j] < 9) deficit += 9 - colCnt[j];
                    if (colCnt[j] == 11) {
                        for (int v = 4; v <= high; v++) andEq(pl[v], omitM[j][v], wordsD[v]);
                    } else if (colCnt[j] + left == 9) {
                        for (int v = 4; v <= high; v++) andEq(pl[v], takeM[j][v], wordsD[v]);
                    }
                }
                if (deficit > weight) return false;
                for (int d = high; d >= low; d--) {
                    int begin = (n && d == popcount(rows[n - 1])) ? start : 0;
                    int nw = wordsD[d], sw = begin >> 6;
                    for (int w = sw; w < nw; w++) {
                        uint64_t b = pl[d][w] & canon[ties][d][w];
                        if (w == sw && (begin & 63)) b &= ~((1ULL << (begin & 63)) - 1);
                        for (; b; b &= b - 1) {
                            int k = (w << 6) + countr_zero(b);
                            U m = masks[d][k];
                            rows[n] = m;
                            for (int j = 0; j < 12; j++) colCnt[j] += (m >> j & 1);
                            Pool nxt;
                            int upper = min(d, weight - d - 4 * (left - 2));
                            for (int v = 4; v <= upper; v++) nxt[v] = pl[v];
                            for (int i = 0; i < n; i++) {
                                U common = m & rows[i];
                                if (popcount(common) < 4) continue;
                                for (int v = 4; v <= upper; v++) andEq(nxt[v], avoid4[common][v], wordsD[v]);
                            }
                            if (self(self, n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), nxt)) return true;
                            for (int j = 0; j < 12; j++) colCnt[j] -= (m >> j & 1);
                        }
                    }
                }
                return false;
            };
            while (!found.load(memory_order_relaxed)) {
                size_t idx = nextTask.fetch_add(1, memory_order_relaxed);
                if (idx >= end) break;
                const auto& tk = tasks[idx];
                copy(tk.rows, tk.rows + SPLIT_DEPTH, rows);
                copy(tk.colCnt, tk.colCnt + 12, colCnt);
                long long before = leaves[t];
                if (visit(visit, SPLIT_DEPTH, tk.weight, tk.high, tk.start, tk.ties, tk.pool)) {
                    found.store(true); break;
                }
                if (!found.load(memory_order_relaxed)) {
                    lock_guard lock(receiptLock);
                    cout << "done-task\t" << idx << '\t' << leaves[t] - before << endl;
                    ++done;
                }
            }
        });
    }
    for (auto& th : pool) th.join();
    long long tl = 0, tc = 0, ts = 0, t12 = 0;
    for (int t = 0; t < nt; t++) { tl += leaves[t]; tc += colOk[t]; ts += hasSup[t]; t12 += has12[t]; }
    cout << "VERIFIER-B 119-d4 first=" << firstRow << (found ? " POSSIBLE" : " EXCLUDED")
         << " tasks=" << tasks.size() << " begin=" << begin << " end=" << end
         << " done=" << done.load() << " leaves=" << tl
         << " colOk=" << tc << " hasSup=" << ts << " has12=" << t12 << endl;
    return found ? 1 : 0;
}
