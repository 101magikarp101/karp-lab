// Optimized exact exclusion (with supports + pack(7,6)) of c11 == 0 (c9=1, c10=11, c11=0)
// for E=198 deg-12 load-119, firstRow=7, pair<=5.
// Maintains Set7 pool7 and colSum[11] INCREMENTALLY inside Phase 1 (dfs6)!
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
constexpr int N6 = 462, W6 = 8;
constexpr int N7 = 330, W7 = 6;
using Set6 = array<uint64_t, W6>;
using Set7 = array<uint64_t, W7>;

U masks6[N6], masks7[N7];
Set6 avoid3_6[2048], avoid5_6[2048], canon6[2048], after6[N6];
Set7 avoid4_7[2048], avoid6_7[2048], take7[11], omit7[11], after7[N7];

inline void setBit6(Set6& s, int k) { s[k >> 6] |= 1ULL << (k & 63); }
inline void andEq6(Set6& a, const Set6& b) { for (int w = 0; w < W6; w++) a[w] &= b[w]; }
inline int pop6(const Set6& a) { int c = 0; for (int w = 0; w < W6; w++) c += popcount(a[w]); return c; }

inline void setBit7(Set7& s, int k) { s[k >> 6] |= 1ULL << (k & 63); }
inline void andEq7(Set7& a, const Set7& b) { for (int w = 0; w < W7; w++) a[w] &= b[w]; }
inline int pop7(const Set7& a) { int c = 0; for (int w = 0; w < W7; w++) c += popcount(a[w]); return c; }
inline int popAnd7(const Set7& a, const Set7& b) {
    int c = 0; for (int w = 0; w < W7; w++) c += popcount(a[w] & b[w]); return c;
}

constexpr int SPLIT = 4;
struct Task { U r[SPLIT]; int cs[11]; U ties; Set6 p6; Set7 p7; };
vector<Task> tasks;
U pR[SPLIT];
int pCS[11]{};

void collect(int n, U ties, Set6 p6, Set7 p7) {
    if (n == SPLIT) {
        Task t; copy(pR, pR + SPLIT, t.r); copy(pCS, pCS + 11, t.cs);
        t.ties = ties; t.p6 = p6; t.p7 = p7;
        tasks.push_back(t); return;
    }
    if (pop6(p6) < 10 - n || pop7(p7) < 7) return;
    Set6 bits;
    for (int w = 0; w < W6; w++) bits[w] = p6[w] & canon6[ties][w];
    for (int w = 0; w < W6; w++) {
        for (uint64_t b = bits[w]; b; b &= b - 1) {
            int k = (w << 6) + countr_zero(b);
            U m = masks6[k];
            pR[n] = m;
            for (int j = 0; j < 11; j++) pCS[j] += (m >> j & 1);
            Set6 n6 = p6;
            andEq6(n6, after6[k]);
            andEq6(n6, avoid5_6[m]);
            Set7 n7 = p7;
            andEq7(n7, avoid6_7[m]);
            for (int i = 0; i < n; i++) {
                U c = m & pR[i];
                int pc = popcount(c);
                if (pc >= 3) andEq6(n6, avoid3_6[c]);
                if (pc >= 4) andEq7(n7, avoid4_7[c]);
            }
            collect(n + 1, ties & ~(m ^ (m << 1)), n6, n7);
            for (int j = 0; j < 11; j++) pCS[j] -= (m >> j & 1);
        }
    }
}

struct Worker {
    U r6[10], r7[7], rows[17], cols[12], blocked[17][17][17];
    int colSum[11];
    vector<U> options;
    long long n10 = 0, n17 = 0, hasSup = 0, has12 = 0;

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
                for (int a = 1; a < 12 && ok; a++)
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
        if (size >= 11 && size <= 12) options.push_back(selected);
        if (size == 12) return;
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
        n17++;
        for (int i = 0; i < 10; i++) rows[i] = r6[i] | (1u << 11);
        for (int i = 0; i < 7; i++) rows[10 + i] = r7[i];
        fill(cols, cols + 12, 0);
        for (int i = 0; i < 17; i++)
            for (int j = 0; j < 12; j++) cols[j] |= (rows[i] >> j & 1) << i;
        for (int i = 0; i < 17; i++)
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
        options.clear();
        supports(0, 131071, 0);
        if (options.empty()) return false;
        hasSup++;
        sort(options.begin(), options.end(), [](U a, U b) { return popcount(a) < popcount(b); });
        if (popcount(options.back()) < 12) return false;
        has12++;
        return pack(options.size(), 7, 6);
    }

    bool dfs7(int n, Set7 pool, atomic<bool>& stop) {
        if (stop.load(memory_order_relaxed)) return false;
        if (n == 7) {
            for (int j = 0; j < 11; j++)
                if (colSum[j] < 9 || colSum[j] > 10) return false;
            return complete();
        }
        int left = 7 - n;
        int need9 = 0;
        for (int j = 0; j < 11; j++) {
            int s = colSum[j];
            if (s > 10 || s + left < 9) return false;
            if (s + left == 9) { need9++; andEq7(pool, take7[j]); }
            if (s == 10) andEq7(pool, omit7[j]);
        }
        if (need9 > 1) return false;
        if (pop7(pool) < left) return false;
        for (int j = 0; j < 11; j++) {
            int s = colSum[j];
            int needMin = max(0, 9 - s);
            if (needMin > 0 && popAnd7(pool, take7[j]) < needMin) return false;
            int minOmit = left - (10 - s);
            if (minOmit > 0 && popAnd7(pool, omit7[j]) < minOmit) return false;
        }
        for (int w = 0; w < W7; w++) {
            for (uint64_t b = pool[w]; b; b &= b - 1) {
                int k = (w << 6) + countr_zero(b);
                U m = masks7[k];
                r7[n] = m;
                for (int j = 0; j < 11; j++) colSum[j] += (m >> j & 1);
                Set7 next = pool;
                andEq7(next, after7[k]);
                andEq7(next, avoid6_7[m]);
                for (int i = 0; i < 10; i++) {
                    U c = m & r6[i];
                    if (popcount(c) >= 4) andEq7(next, avoid4_7[c]);
                }
                for (int i = 0; i < n; i++) {
                    U c = m & r7[i];
                    if (popcount(c) >= 4) andEq7(next, avoid4_7[c]);
                }
                if (dfs7(n + 1, next, stop)) return true;
                for (int j = 0; j < 11; j++) colSum[j] -= (m >> j & 1);
            }
        }
        return false;
    }

    bool dfs6(int n, U ties, Set6 p6, Set7 p7, atomic<bool>& stop) {
        if (stop.load(memory_order_relaxed)) return false;
        if (n == 10) {
            n10++;
            return dfs7(0, p7, stop);
        }
        int rem6 = 10 - n;
        if (pop6(p6) < rem6 || pop7(p7) < 7) return false;
        if (n >= 7) {
            int low = 0;
            for (int j = 0; j < 11; j++) {
                int maxReach = colSum[j] + rem6 + min(7, popAnd7(p7, take7[j]));
                if (maxReach < 9) return false;
                if (maxReach == 9) low++;
            }
            if (low > 1) return false;
        }
        Set6 bits;
        for (int w = 0; w < W6; w++) bits[w] = p6[w] & canon6[ties][w];
        for (int w = 0; w < W6; w++) {
            for (uint64_t b = bits[w]; b; b &= b - 1) {
                int k = (w << 6) + countr_zero(b);
                U m = masks6[k];
                r6[n] = m;
                for (int j = 0; j < 11; j++) colSum[j] += (m >> j & 1);
                Set6 n6 = p6;
                andEq6(n6, after6[k]);
                andEq6(n6, avoid5_6[m]);
                Set7 n7 = p7;
                andEq7(n7, avoid6_7[m]);
                for (int i = 0; i < n; i++) {
                    U c = m & r6[i];
                    int pc = popcount(c);
                    if (pc >= 3) andEq6(n6, avoid3_6[c]);
                    if (pc >= 4) andEq7(n7, avoid4_7[c]);
                }
                if (dfs6(n + 1, ties & ~(m ^ (m << 1)), n6, n7, stop)) return true;
                for (int j = 0; j < 11; j++) colSum[j] -= (m >> j & 1);
            }
        }
        return false;
    }
};

int main(int argc, char** argv) {
    int nthreads = argc > 1 ? stoi(argv[1]) : 10;
    int i6 = 0, i7 = 0;
    for (U m = 0; m < 2048; m++) {
        if (popcount(m) == 6) masks6[i6++] = m;
        if (popcount(m) == 7) masks7[i7++] = m;
    }
    for (int k = 0; k < N6; k++) {
        U m = masks6[k];
        for (U t = 0; t < 2048; t++) {
            if (popcount(t & m) < 3) setBit6(avoid3_6[t], k);
            if (popcount(t & m) < 5) setBit6(avoid5_6[t], k);
            if (!(t & m & ~(m << 1))) setBit6(canon6[t], k);
        }
        for (int k2 = k + 1; k2 < N6; k2++) setBit6(after6[k], k2);
    }
    for (int k = 0; k < N7; k++) {
        U m = masks7[k];
        for (U t = 0; t < 2048; t++) {
            if (popcount(t & m) < 4) setBit7(avoid4_7[t], k);
            if (popcount(t & m) < 6) setBit7(avoid6_7[t], k);
        }
        for (int j = 0; j < 11; j++) {
            if (m >> j & 1) setBit7(take7[j], k);
            else setBit7(omit7[j], k);
        }
        for (int k2 = k + 1; k2 < N7; k2++) setBit7(after7[k], k2);
    }
    collect(0, 0x7fe, avoid3_6[0], avoid4_7[0]);
    cout << "tasks=" << tasks.size() << endl;
    atomic<size_t> nextTask{0}, doneTask{0};
    atomic<bool> found{false};
    vector<Worker> workers(nthreads);
    vector<thread> pool;
    for (int t = 0; t < nthreads; t++) {
        pool.emplace_back([&, t]() {
            auto& wk = workers[t];
            while (!found.load(memory_order_relaxed)) {
                size_t i = nextTask.fetch_add(1, memory_order_relaxed);
                if (i >= tasks.size()) break;
                copy(tasks[i].r, tasks[i].r + SPLIT, wk.r6);
                copy(tasks[i].cs, tasks[i].cs + 11, wk.colSum);
                if (wk.dfs6(SPLIT, tasks[i].ties, tasks[i].p6, tasks[i].p7, found)) {
                    found.store(true);
                    break;
                }
                size_t d = doneTask.fetch_add(1, memory_order_relaxed) + 1;
                if (d % 200 == 0) cerr << "done " << d << "/" << tasks.size() << endl;
            }
        });
    }
    for (auto& th : pool) th.join();
    long long tot10 = 0, tot17 = 0, totSup = 0, tot12 = 0;
    for (auto& wk : workers) {
        tot10 += wk.n10; tot17 += wk.n17; totSup += wk.hasSup; tot12 += wk.has12;
    }
    cout << "119-first7-col10-c0 (c11=0, pair<=5):"
         << (found ? " POSSIBLE" : " EXCLUDED")
         << " tasks=" << tasks.size() << " n10=" << tot10
         << " n17=" << tot17 << " hasSup=" << totSup << " has12=" << tot12 << endl;
}
