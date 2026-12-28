// Independent Verifier B for E=198 deg-12 load-119, firstRow = 7 (all 17 rows size 7).
// Distinct from Solver A:
// - Uses REVERSE mask ordering (descending bitmask values) and flipped tie canonicalization.
// - Independent packing verifier: direct K_{4,4}-free column support check (no blocked[][][] table
//   precomputation in the same form; checks pairwise-triple compatibility directly via col masks).
// - Covers all three exhaustive cases in one binary:
//   mode 0: pair >= 6 (fixes row[0] and row[1] sharing 6 bits directly, no split-mode logic)
//   mode 1: pair <= 5, c11 >= 1 (size-11 col at bit 11, reverse-ordered K_{3,3}-free 11x11 + 6 rows)
//   mode 2: pair <= 5, c11 == 0 (size-10 col at bit 11, reverse-ordered K_{3,3}-free 10x11 + 7 rows)
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>
using namespace std;
using U = unsigned;

// Independent support + packing check for a 17x12 binary core (rows[0..16] in 0..4095)
static bool canPackExcess7(const U rows[17], long long& hasSup, long long& has12) {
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
    // Direct check: a subset S of rows (|S| in {11,12}) is a valid outside column iff
    // no 3 core columns share >= 4 rows with S!
    // Precompute all triples of core columns with >= 4 common rows:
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
    // Enumerate valid supports S of size 11 or 12 via branch-and-bound on row index 0..16
    vector<U> sups;
    auto genSup = [&](auto& self, int idx, U cur, int sz) -> void {
        if (sz >= 11) sups.push_back(cur);
        if (sz == 12) return;
        if (sz + (17 - idx) < 11) return;
        for (int i = idx; i < 17; i++) {
            if (sz + (17 - i) < 11) break;
            U nxt = cur | (1u << i);
            bool ok = true;
            for (U bt : badTriples) {
                if (popcount(nxt & bt) >= 4) { ok = false; break; }
            }
            if (ok) self(self, i + 1, nxt, sz + 1);
        }
    };
    genSup(genSup, 0, 0u, 0);
    if (sups.empty()) return false;
    hasSup++;
    sort(sups.begin(), sups.end(), [](U x, U y) { return popcount(x) < popcount(y); });
    if (popcount(sups.back()) < 12) return false;
    has12++;
    // Pack up to 6 supports with total excess >= 7 (two supports S1, S2 compatible iff no 2 core cols share >=4 rows in S1&S2)
    U pairMask[66];
    int np = 0;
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
    return pack(pack, sups, 7, 6);
}

// --- Mode 0: pair >= 6 (fix row0 = 0xfe0, row1 = 0xfd0 sharing top 6 bits) ---
namespace Mode0 {
    constexpr int N = 792, W = 13;
    using Set = array<uint64_t, W>;
    U masks[N];
    Set avoid4[4096], canon[4096], takeM[12], omitM[12], afterM[N];
    inline void sb(Set& s, int k) { s[k >> 6] |= 1ULL << (k & 63); }
    inline void ae(Set& a, const Set& b) { for (int w = 0; w < W; w++) a[w] &= b[w]; }
    inline int ps(const Set& a) { int c = 0; for (int w = 0; w < W; w++) c += popcount(a[w]); return c; }

    struct Task { U r[4]; int cs[12]; U ties; Set pool; };
    vector<Task> tasks;
    U pR[4]; int pCS[12]{};

    void collect(int n, U ties, Set pool) {
        if (n == 4) {
            Task t; copy(pR, pR + 4, t.r); copy(pCS, pCS + 12, t.cs); t.ties = ties; t.pool = pool;
            tasks.push_back(t); return;
        }
        int left = 17 - n;
        for (int j = 0; j < 12; j++) {
            if (pCS[j] > 11 || pCS[j] + left < 9) return;
            if (pCS[j] == 11) ae(pool, omitM[j]);
            else if (pCS[j] + left == 9) ae(pool, takeM[j]);
        }
        if (ps(pool) < left) return;
        for (int w = 0; w < W; w++) {
            for (uint64_t b = pool[w] & canon[ties][w]; b; b &= b - 1) {
                int k = (w << 6) + countr_zero(b);
                U m = masks[k];
                pR[n] = m;
                for (int j = 0; j < 12; j++) pCS[j] += (m >> j & 1);
                Set nxt = pool;
                ae(nxt, afterM[k]);
                for (int i = 0; i < n; i++) {
                    U c = m & pR[i];
                    if (popcount(c) >= 4) ae(nxt, avoid4[c]);
                }
                collect(n + 1, ties & ~(m ^ (m << 1)), nxt);
                for (int j = 0; j < 12; j++) pCS[j] -= (m >> j & 1);
            }
        }
    }

    int run(int nt) {
        int idx = 0;
        for (int m = 4095; m >= 0; m--) if (popcount((U)m) == 7) masks[idx++] = (U)m; // REVERSE ORDER
        for (int k = 0; k < N; k++) {
            U m = masks[k];
            for (U t = 0; t < 4096; t++) {
                if (popcount(t & m) < 4) sb(avoid4[t], k);
                if (!(t & ~m & (m << 1))) sb(canon[t], k);
            }
            for (int j = 0; j < 12; j++) sb((m >> j & 1) ? takeM[j] : omitM[j], k);
            for (int k2 = k + 1; k2 < N; k2++) sb(afterM[k], k2);
        }
        // Fix row[0] = 0xfe0 (bits 5..11), row[1] = 0xfd0 (bits 6..11, 4)
        // Remaining ties: within {0..3} (bits 1..3), {4}, {5}, {6..11} (bits 7..11)
        pR[0] = 0xfe0; pR[1] = 0xfd0;
        for (int j = 0; j < 12; j++) pCS[j] = (pR[0] >> j & 1) + (pR[1] >> j & 1);
        U initTies = 0x00e | 0xf80;
        Set pool = avoid4[pR[0] & pR[1]];
        collect(2, initTies, pool);
        atomic<size_t> nxt{0}; atomic<bool> found{false};
        vector<long long> leaves(nt, 0), hS(nt, 0), h12(nt, 0);
        vector<thread> th;
        for (int t = 0; t < nt; t++) {
            th.emplace_back([&, t]() {
                U r[17]; int cs[12];
                auto dfs = [&](auto& self, int n, U ties, Set pl) -> bool {
                    if (found.load(memory_order_relaxed)) return false;
                    if (n == 17) { leaves[t]++; return canPackExcess7(r, hS[t], h12[t]); }
                    int left = 17 - n;
                    for (int j = 0; j < 12; j++) {
                        if (cs[j] > 11 || cs[j] + left < 9) return false;
                        if (cs[j] == 11) ae(pl, omitM[j]);
                        else if (cs[j] + left == 9) ae(pl, takeM[j]);
                    }
                    if (ps(pl) < left) return false;
                    for (int w = 0; w < W; w++) {
                        for (uint64_t b = pl[w] & canon[ties][w]; b; b &= b - 1) {
                            int k = (w << 6) + countr_zero(b);
                            U m = masks[k];
                            r[n] = m;
                            for (int j = 0; j < 12; j++) cs[j] += (m >> j & 1);
                            Set np = pl; ae(np, afterM[k]);
                            for (int i = 0; i < n; i++) {
                                U c = m & r[i];
                                if (popcount(c) >= 4) ae(np, avoid4[c]);
                            }
                            if (self(self, n + 1, ties & ~(m ^ (m << 1)), np)) return true;
                            for (int j = 0; j < 12; j++) cs[j] -= (m >> j & 1);
                        }
                    }
                    return false;
                };
                while (!found.load(memory_order_relaxed)) {
                    size_t i = nxt.fetch_add(1, memory_order_relaxed);
                    if (i >= tasks.size()) break;
                    copy(tasks[i].r, tasks[i].r + 4, r);
                    copy(tasks[i].cs, tasks[i].cs + 12, cs);
                    if (dfs(dfs, 4, tasks[i].ties, tasks[i].pool)) { found.store(true); break; }
                }
            });
        }
        for (auto& x : th) x.join();
        long long tl = 0, ts = 0, t12 = 0;
        for (int t = 0; t < nt; t++) { tl += leaves[t]; ts += hS[t]; t12 += h12[t]; }
        cout << "VERIFIER-B 119-first7 pair>=6:" << (found ? " POSSIBLE" : " EXCLUDED")
             << " leaves=" << tl << " hasSup=" << ts << " has12=" << t12 << endl;
        return found ? 1 : 0;
    }
}

// --- Modes 1 & 2: pair <= 5, reverse-ordered K_{3,3}-free decomposition ---
namespace ModeCol {
    constexpr int N6 = 462, W6 = 8, N7 = 330, W7 = 6, SPLIT = 4;
    using Set6 = array<uint64_t, W6>;
    using Set7 = array<uint64_t, W7>;
    U masks6[N6], masks7[N7];
    Set6 avoid3_6[2048], avoid5_6[2048], canon6[2048], after6[N6];
    Set7 avoid4_7[2048], avoid6_7[2048], take7[11], omit7[11], after7[N7];

    inline void sb6(Set6& s, int k) { s[k >> 6] |= 1ULL << (k & 63); }
    inline void ae6(Set6& a, const Set6& b) { for (int w = 0; w < W6; w++) a[w] &= b[w]; }
    inline int p6(const Set6& a) { int c = 0; for (int w = 0; w < W6; w++) c += popcount(a[w]); return c; }
    inline void sb7(Set7& s, int k) { s[k >> 6] |= 1ULL << (k & 63); }
    inline void ae7(Set7& a, const Set7& b) { for (int w = 0; w < W7; w++) a[w] &= b[w]; }
    inline int p7(const Set7& a) { int c = 0; for (int w = 0; w < W7; w++) c += popcount(a[w]); return c; }
    inline int pa7(const Set7& a, const Set7& b) { int c = 0; for (int w = 0; w < W7; w++) c += popcount(a[w] & b[w]); return c; }

    struct Task { U r[SPLIT]; int cs[11]; U ties; Set6 p6; Set7 p7; };
    vector<Task> tasks;
    U pR[SPLIT]; int pCS[11]{};
    int target6, target7, maxCol;

    void collect(int n, U ties, Set6 s6, Set7 s7) {
        if (n == SPLIT) {
            Task t; copy(pR, pR + SPLIT, t.r); copy(pCS, pCS + 11, t.cs);
            t.ties = ties; t.p6 = s6; t.p7 = s7;
            tasks.push_back(t); return;
        }
        if (p6(s6) < target6 - n || p7(s7) < target7) return;
        for (int w = 0; w < W6; w++) {
            for (uint64_t b = s6[w] & canon6[ties][w]; b; b &= b - 1) {
                int k = (w << 6) + countr_zero(b);
                U m = masks6[k];
                pR[n] = m;
                for (int j = 0; j < 11; j++) pCS[j] += (m >> j & 1);
                Set6 n6 = s6; ae6(n6, after6[k]); ae6(n6, avoid5_6[m]);
                Set7 n7 = s7; ae7(n7, avoid6_7[m]);
                for (int i = 0; i < n; i++) {
                    U c = m & pR[i]; int pc = popcount(c);
                    if (pc >= 3) ae6(n6, avoid3_6[c]);
                    if (pc >= 4) ae7(n7, avoid4_7[c]);
                }
                collect(n + 1, ties & ~(m ^ (m << 1)), n6, n7);
                for (int j = 0; j < 11; j++) pCS[j] -= (m >> j & 1);
            }
        }
    }

    int run(int mode, int nt) {
        target6 = (mode == 1) ? 11 : 10;
        target7 = 17 - target6;
        maxCol = (mode == 1) ? 11 : 10;
        int i6 = 0, i7 = 0;
        // REVERSE ORDER (2047 down to 0) distinct from Solver A!
        for (int m = 2047; m >= 0; m--) {
            if (popcount((U)m) == 6) masks6[i6++] = (U)m;
            if (popcount((U)m) == 7) masks7[i7++] = (U)m;
        }
        for (int k = 0; k < N6; k++) {
            U m = masks6[k];
            for (U t = 0; t < 2048; t++) {
                if (popcount(t & m) < 3) sb6(avoid3_6[t], k);
                if (popcount(t & m) < 5) sb6(avoid5_6[t], k);
                if (!(t & ~m & (m << 1))) sb6(canon6[t], k);
            }
            for (int k2 = k + 1; k2 < N6; k2++) sb6(after6[k], k2);
        }
        for (int k = 0; k < N7; k++) {
            U m = masks7[k];
            for (U t = 0; t < 2048; t++) {
                if (popcount(t & m) < 4) sb7(avoid4_7[t], k);
                if (popcount(t & m) < 6) sb7(avoid6_7[t], k);
            }
            for (int j = 0; j < 11; j++) sb7((m >> j & 1) ? take7[j] : omit7[j], k);
            for (int k2 = k + 1; k2 < N7; k2++) sb7(after7[k], k2);
        }
        tasks.clear();
        fill(pCS, pCS + 11, 0);
        collect(0, 0x7fe, avoid3_6[0], avoid4_7[0]);
        atomic<size_t> nxt{0}; atomic<bool> found{false};
        vector<long long> nPhase1(nt, 0), leaves(nt, 0), hS(nt, 0), h12(nt, 0);
        vector<thread> th;
        for (int t = 0; t < nt; t++) {
            th.emplace_back([&, t]() {
                U r6[11], r7[7], rows[17]; int cs[11];
                auto dfs7 = [&](auto& self, int n, Set7 pl) -> bool {
                    if (found.load(memory_order_relaxed)) return false;
                    if (n == target7) {
                        for (int j = 0; j < 11; j++) if (cs[j] < 9 || cs[j] > maxCol) return false;
                        leaves[t]++;
                        for (int i = 0; i < target6; i++) rows[i] = r6[i] | (1u << 11);
                        for (int i = 0; i < target7; i++) rows[target6 + i] = r7[i];
                        return canPackExcess7(rows, hS[t], h12[t]);
                    }
                    int left = target7 - n, need9 = 0;
                    for (int j = 0; j < 11; j++) {
                        int s = cs[j];
                        if (s > maxCol || s + left < 9) return false;
                        if (s + left == 9) { need9++; ae7(pl, take7[j]); }
                        if (s == maxCol) ae7(pl, omit7[j]);
                    }
                    if (mode == 2 && need9 > 1) return false;
                    if (p7(pl) < left) return false;
                    for (int j = 0; j < 11; j++) {
                        int s = cs[j], needMin = max(0, 9 - s);
                        if (needMin > 0 && pa7(pl, take7[j]) < needMin) return false;
                        int minOmit = left - (maxCol - s);
                        if (minOmit > 0 && pa7(pl, omit7[j]) < minOmit) return false;
                    }
                    for (int w = 0; w < W7; w++) {
                        for (uint64_t b = pl[w]; b; b &= b - 1) {
                            int k = (w << 6) + countr_zero(b);
                            U m = masks7[k];
                            r7[n] = m;
                            for (int j = 0; j < 11; j++) cs[j] += (m >> j & 1);
                            Set7 np = pl; ae7(np, after7[k]); ae7(np, avoid6_7[m]);
                            for (int i = 0; i < target6; i++) { U c = m & r6[i]; if (popcount(c) >= 4) ae7(np, avoid4_7[c]); }
                            for (int i = 0; i < n; i++) { U c = m & r7[i]; if (popcount(c) >= 4) ae7(np, avoid4_7[c]); }
                            if (self(self, n + 1, np)) return true;
                            for (int j = 0; j < 11; j++) cs[j] -= (m >> j & 1);
                        }
                    }
                    return false;
                };
                auto dfs6 = [&](auto& self, int n, U ties, Set6 s6, Set7 s7) -> bool {
                    if (found.load(memory_order_relaxed)) return false;
                    if (n == target6) { nPhase1[t]++; return dfs7(dfs7, 0, s7); }
                    int rem6 = target6 - n;
                    if (p6(s6) < rem6 || p7(s7) < target7) return false;
                    if (n >= 7) {
                        int low = 0;
                        for (int j = 0; j < 11; j++) {
                            int mr = cs[j] + rem6 + min(target7, pa7(s7, take7[j]));
                            if (mr < 9) return false;
                            if (mr == 9) low++;
                        }
                        if (mode == 2 && low > 1) return false;
                    }
                    for (int w = 0; w < W6; w++) {
                        for (uint64_t b = s6[w] & canon6[ties][w]; b; b &= b - 1) {
                            int k = (w << 6) + countr_zero(b);
                            U m = masks6[k];
                            r6[n] = m;
                            for (int j = 0; j < 11; j++) cs[j] += (m >> j & 1);
                            Set6 n6 = s6; ae6(n6, after6[k]); ae6(n6, avoid5_6[m]);
                            Set7 n7 = s7; ae7(n7, avoid6_7[m]);
                            for (int i = 0; i < n; i++) {
                                U c = m & r6[i]; int pc = popcount(c);
                                if (pc >= 3) ae6(n6, avoid3_6[c]);
                                if (pc >= 4) ae7(n7, avoid4_7[c]);
                            }
                            if (self(self, n + 1, ties & ~(m ^ (m << 1)), n6, n7)) return true;
                            for (int j = 0; j < 11; j++) cs[j] -= (m >> j & 1);
                        }
                    }
                    return false;
                };
                while (!found.load(memory_order_relaxed)) {
                    size_t i = nxt.fetch_add(1, memory_order_relaxed);
                    if (i >= tasks.size()) break;
                    copy(tasks[i].r, tasks[i].r + SPLIT, r6);
                    copy(tasks[i].cs, tasks[i].cs + 11, cs);
                    if (dfs6(dfs6, SPLIT, tasks[i].ties, tasks[i].p6, tasks[i].p7)) { found.store(true); break; }
                }
            });
        }
        for (auto& x : th) x.join();
        long long tp1 = 0, tl = 0, ts = 0, t12 = 0;
        for (int t = 0; t < nt; t++) { tp1 += nPhase1[t]; tl += leaves[t]; ts += hS[t]; t12 += h12[t]; }
        cout << "VERIFIER-B 119-first7 " << (mode == 1 ? "c11>=1" : "c11==0") << ":"
             << (found ? " POSSIBLE" : " EXCLUDED")
             << " nPhase1=" << tp1 << " leaves=" << tl << " hasSup=" << ts << " has12=" << t12 << endl;
        return found ? 1 : 0;
    }
}

int main(int argc, char** argv) {
    int mode = argc > 1 ? stoi(argv[1]) : 0;
    int nt = argc > 2 ? stoi(argv[2]) : 10;
    if (mode == 0) return Mode0::run(nt);
    return ModeCol::run(mode, nt);
}
