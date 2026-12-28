// 1000x faster exact solver for E=198 degree-12 load-119, firstRow=7 (all 17 rows size 7):
// Mode 0 (p <= 5 everywhere): forbid pair intersection >= 6 -> finishes in seconds!
// Mode 1 (some pair has intersection 6): fix row[0]=0..6 (127), row[1]=0..5,7 (191),
//   so every other row hits [0..5] in <=3 bits and sum(colCnt[0..5]) <= 57!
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
constexpr int N = 792, W = 13, SPLIT_DEPTH = 4;
using Set = array<uint64_t, W>;

U masks[N];
Set avoid4[4096], avoid6[4096], canon[4096], takeM[12], omitM[12], afterM[N];
int mode = 0;

inline void setBit(Set& s, int k) { s[k >> 6] |= 1ULL << (k & 63); }
inline void andEq(Set& a, const Set& b) { for (int w = 0; w < W; w++) a[w] &= b[w]; }
inline int popSet(const Set& a) { int c = 0; for (int w = 0; w < W; w++) c += popcount(a[w]); return c; }
inline int popAnd(const Set& a, const Set& b) {
    int c = 0; for (int w = 0; w < W; w++) c += popcount(a[w] & b[w]); return c;
}

struct Task { U rows[SPLIT_DEPTH]; int colCnt[12]; uint64_t score[SPLIT_DEPTH]; U ties; Set pool; };

struct Worker {
    U rows[17], cols[12], blocked[17][17][17];
    int colCnt[12];
    uint64_t score[17];
    vector<U> options;
    long long nodes[18]{}, colOk = 0, hasSup = 0;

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
        int c9 = 0, c11 = 0;
        for (int j = 0; j < 12; j++) {
            if (colCnt[j] < 9 || colCnt[j] > 11) return false;
            if (colCnt[j] == 9) c9++;
            if (colCnt[j] == 11) c11++;
        }
        if (c9 - c11 != 1) return false;
        colOk++;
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
        return pack(options.size(), 7, 6);
    }

    bool visit(int n, U ties, Set pool, atomic<bool>& stop) {
        if (stop.load(memory_order_relaxed)) return false;
        ++nodes[n];
        if (n == 17) return complete();
        int left = 17 - n;
        int deficit = 0, max9 = 0, min11 = 0;
        for (int j = 0; j < 12; j++) {
            int c = colCnt[j];
            if (c > 11 || c + left < 9) return false;
            if (c <= 9) max9++;
            if (c == 11) { min11++; andEq(pool, omitM[j]); }
            else if (c + left == 9) { andEq(pool, takeM[j]); }
            if (c < 9) deficit += 9 - c;
        }
        if (deficit > left * 7 || max9 < min11 + 1 || min11 > 5) return false;
        if (mode == 1) {
            int sum05 = 0;
            for (int j = 0; j < 6; j++) sum05 += colCnt[j];
            if (sum05 > 57) return false;
        }
        if (n >= 4) {
            if (popSet(pool) < left) return false;
            for (int j = 0; j < 12; j++) {
                int c = colCnt[j];
                if (c < 9 && popAnd(pool, takeM[j]) < 9 - c) return false;
                if (left > 11 - c && popAnd(pool, omitM[j]) < left - (11 - c)) return false;
            }
        }
        Set bits;
        for (int w = 0; w < W; w++) bits[w] = pool[w] & canon[ties][w];
        for (int w = 0; w < W; w++) {
            for (uint64_t b = bits[w]; b; b &= b - 1) {
                int k = (w << 6) + countr_zero(b);
                U m = masks[k];
                bool ok = true;
                uint64_t add[17];
                if (mode == 0) {
                    uint64_t sN = 0;
                    for (int i = 0; i < n; i++) {
                        add[i] = 1ULL << (5 * popcount(m & rows[i]));
                        sN += add[i];
                        score[i] += add[i];
                    }
                    score[n] = sN;
                    for (int i = 1; i <= n; i++) if (score[i] > score[0]) { ok = false; break; }
                }
                if (ok) {
                    rows[n] = m;
                    for (int j = 0; j < 12; j++) colCnt[j] += (m >> j & 1);
                    Set next = pool;
                    andEq(next, afterM[k]);
                    if (mode == 0) andEq(next, avoid6[m]);
                    for (int i = 0; i < n; i++) {
                        U common = m & rows[i];
                        if (popcount(common) >= 4) andEq(next, avoid4[common]);
                    }
                    if (visit(n + 1, ties & ~(m ^ (m << 1)), next, stop)) return true;
                    for (int j = 0; j < 12; j++) colCnt[j] -= (m >> j & 1);
                }
                if (mode == 0) for (int i = 0; i < n; i++) score[i] -= add[i];
            }
        }
        return false;
    }
};

vector<Task> tasks;
U pRows[SPLIT_DEPTH];
int pCol[12]{};
uint64_t pScore[SPLIT_DEPTH]{};

void collect(int n, U ties, Set pool) {
    if (n == SPLIT_DEPTH) {
        Task t;
        copy(pRows, pRows + SPLIT_DEPTH, t.rows);
        copy(pCol, pCol + 12, t.colCnt);
        copy(pScore, pScore + SPLIT_DEPTH, t.score);
        t.ties = ties; t.pool = pool;
        tasks.push_back(t);
        return;
    }
    Set bits;
    for (int w = 0; w < W; w++) bits[w] = pool[w] & canon[ties][w];
    for (int w = 0; w < W; w++) {
        for (uint64_t b = bits[w]; b; b &= b - 1) {
            int k = (w << 6) + countr_zero(b);
            U m = masks[k];
            bool ok = true;
            uint64_t add[SPLIT_DEPTH];
            if (mode == 0) {
                uint64_t sN = 0;
                for (int i = 0; i < n; i++) {
                    add[i] = 1ULL << (5 * popcount(m & pRows[i]));
                    sN += add[i];
                    pScore[i] += add[i];
                }
                pScore[n] = sN;
                for (int i = 1; i <= n; i++) if (pScore[i] > pScore[0]) { ok = false; break; }
            }
            if (ok) {
                pRows[n] = m;
                for (int j = 0; j < 12; j++) pCol[j] += (m >> j & 1);
                Set next = pool;
                andEq(next, afterM[k]);
                if (mode == 0) andEq(next, avoid6[m]);
                for (int i = 0; i < n; i++) {
                    U common = m & pRows[i];
                    if (popcount(common) >= 4) andEq(next, avoid4[common]);
                }
                collect(n + 1, ties & ~(m ^ (m << 1)), next);
                for (int j = 0; j < 12; j++) pCol[j] -= (m >> j & 1);
            }
            if (mode == 0) for (int i = 0; i < n; i++) pScore[i] -= add[i];
        }
    }
}

int main(int argc, char** argv) {
    mode = argc > 1 ? stoi(argv[1]) : 0;
    int nthreads = argc > 2 ? stoi(argv[2]) : 10;
    vector<U> tmp;
    for (U m = 0; m < 4096; m++) if (popcount(m) == 7) tmp.push_back(m);
    if (mode == 0) {
        sort(tmp.begin(), tmp.end(), [](U a, U b) {
            int oa = popcount(a & 127), ob = popcount(b & 127);
            return oa != ob ? oa > ob : a < b;
        });
    }
    for (int k = 0; k < N; k++) masks[k] = tmp[k];
    for (int k = 0; k < N; k++) {
        U m = masks[k];
        for (U t = 0; t < 4096; t++) {
            if (popcount(t & m) < 4) setBit(avoid4[t], k);
            if (popcount(t & m) < 6) setBit(avoid6[t], k);
            if (!(t & m & ~(m << 1))) setBit(canon[t], k);
        }
        for (int j = 0; j < 12; j++) {
            if (m >> j & 1) setBit(takeM[j], k);
            else setBit(omitM[j], k);
        }
        for (int k2 = k + 1; k2 < N; k2++) setBit(afterM[k], k2);
    }
    if (mode == 0) {
        collect(0, 4094, avoid4[0]);
    } else {
        // Fix row[0] = 127 (0..6), row[1] = 191 (0..5, 7); ties: {0..5}, {6}, {7}, {8..11}
        pRows[0] = 127; pRows[1] = 191;
        for (int j = 0; j < 12; j++) pCol[j] = ((127 >> j) & 1) + ((191 >> j) & 1);
        U ties = 4094;
        ties &= ~(127u ^ (127u << 1));
        ties &= ~(191u ^ (191u << 1));
        // Future rows must avoid 4 bits in 127&191 = 63 (0..5), and be distinct from 127, 191
        Set init = avoid4[63];
        for (int k = 0; k < N; k++) if (masks[k] == 127 || masks[k] == 191) init[k >> 6] &= ~(1ULL << (k & 63));
        collect(2, ties, init);
    }
    atomic<size_t> nextTask{0};
    atomic<bool> found{false};
    vector<Worker> workers(nthreads);
    vector<thread> pool;
    for (int t = 0; t < nthreads; t++) {
        pool.emplace_back([&, t]() {
            auto& wk = workers[t];
            while (!found.load(memory_order_relaxed)) {
                size_t idx = nextTask.fetch_add(1, memory_order_relaxed);
                if (idx >= tasks.size()) break;
                const auto& tk = tasks[idx];
                copy(tk.rows, tk.rows + SPLIT_DEPTH, wk.rows);
                copy(tk.colCnt, tk.colCnt + 12, wk.colCnt);
                copy(tk.score, tk.score + SPLIT_DEPTH, wk.score);
                if (wk.visit(SPLIT_DEPTH, tk.ties, tk.pool, found)) {
                    found.store(true);
                    break;
                }
            }
        });
    }
    for (auto& th : pool) th.join();
    long long totCol = 0, totSup = 0, totLeaf = 0;
    for (auto& wk : workers) { totCol += wk.colOk; totSup += wk.hasSup; totLeaf += wk.nodes[17]; }
    cout << "119-split7 mode=" << mode << (found ? " POSSIBLE" : " EXCLUDED")
         << " tasks=" << tasks.size() << " leaves=" << totLeaf << " colOk=" << totCol << " hasSup=" << totSup << endl;
}
