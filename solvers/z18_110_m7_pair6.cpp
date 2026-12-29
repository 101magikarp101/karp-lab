// Exact solver for ALL load-110 max-row-7 cores (17 rows in [4,7], sum=110, 11 cols >= 8)
// containing ANY pair of size-7 rows sharing >= 6 columns (both p=7 and p=6!).
// Uses exact selectRows (triples bitset) + forbidden-quadruple packQ().
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;
using U = unsigned;
constexpr int WIDTH = 11, LIMIT = 1 << WIDTH, W = 8;
using Set = array<uint64_t, W>;
using Pool = array<Set, 8>;
using Triples = bitset<165>;

vector<U> masks[8];
Pool avoid4[LIMIT], canon[LIMIT], containing[LIMIT];
Triples triples[LIMIT];
mutex outMtx;

struct Worker {
    U rows[17], cols[11];
    int columns[11]{};
    vector<U> options;
    Triples on[18]{}, tw[18]{}, th[18]{}, four[18]{};
    static constexpr int MAXB = 1024, MW = MAXB / 64;
    uint64_t adj[MAXB][MW];
    uint8_t gains[MAXB];
    U pairMasks[55];
    int nPairs = 0;
    long long leaves = 0, passed = 0, packed = 0;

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
                uint64_t next[MW]; int ncand = 0;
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
        for (int p = 0; p < nPairs; p++) if (popcount(common & pairMasks[p]) >= 4) return false;
        return true;
    }
    bool packSlow(int n, int left, int slots) {
        if (left <= 0) return true;
        if (!slots) return false;
        for (int i = n - 1; i >= 0; i--) {
            int g = popcount(options[i]) - 10;
            if (g * slots < left) break;
            if (g >= left) return true;
            vector<U> save;
            for (int j = 0; j <= i; j++) if (isCompatSlow(options[i], options[j])) save.push_back(options[j]);
            int end = save.size();
            options.swap(save);
            bool f = packSlow(end, left - g, slots - 1);
            options.swap(save);
            if (f) return true;
        }
        return false;
    }
    bool pack(int n, int left, int slots) {
        if (n > MAXB) {
            nPairs = 0;
            for (int a = 1; a < 11; a++) for (int b = 0; b < a; b++) { U pm = cols[a] & cols[b]; if (popcount(pm) >= 4) pairMasks[nPairs++] = pm; }
            return packSlow(n, left, slots);
        }
        int curW = (n + 63) >> 6;
        uint64_t inRow[17][MW];
        for (int r = 0; r < 17; r++) for (int w = 0; w < curW; w++) inRow[r][w] = 0;
        for (int i = 0; i < n; i++) {
            U oi = options[i]; gains[i] = uint8_t(popcount(oi) - 10);
            uint64_t bit = 1ULL << (i & 63); int iw = i >> 6;
            for (U x = oi; x; x &= x - 1) inRow[countr_zero(x)][iw] |= bit;
        }
        uint64_t allMask[MW]{};
        for (int w = 0; w < curW - 1; w++) allMask[w] = ~0ULL;
        int rem = n & 63; allMask[curW - 1] = rem ? ((1ULL << rem) - 1) : ~0ULL;
        for (int i = 0; i < n; i++) for (int w = 0; w < curW; w++) adj[i][w] = allMask[w];
        for (int a = 1; a < 11; a++) for (int b = 0; b < a; b++) {
            U pm = cols[a] & cols[b]; if (popcount(pm) < 4) continue;
            int idx[17], len = 0; for (U x = pm; x; x &= x - 1) idx[len++] = countr_zero(x);
            for (int i0 = 0; i0 < len; i0++) for (int i1 = i0 + 1; i1 < len; i1++) {
                uint64_t ab[MW]; bool any = false;
                for (int w = 0; w < curW; w++) { ab[w] = inRow[idx[i0]][w] & inRow[idx[i1]][w]; any |= ab[w] != 0; }
                if (!any) continue;
                for (int i2 = i1 + 1; i2 < len; i2++) {
                    uint64_t abc[MW]; bool any2 = false;
                    for (int w = 0; w < curW; w++) { abc[w] = ab[w] & inRow[idx[i2]][w]; any2 |= abc[w] != 0; }
                    if (!any2) continue;
                    for (int i3 = i2 + 1; i3 < len; i3++) {
                        uint64_t q[MW], nq[MW]; bool any3 = false;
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
        if (curW == 1) return packBit1(allMask[0], left, slots);
        return packBit(allMask, curW - 1, left, slots);
    }

    void complete() {
        leaves++;
        fill(cols, cols + 11, 0);
        for (int i = 0; i < 17; i++) for (int j = 0; j < 11; j++) cols[j] |= (rows[i] >> j & 1) << i;
        options.clear();
        for (int i = 0; i < 11; i++) {
            auto t = triples[rows[i]];
            on[i + 1] = on[i] | t; tw[i + 1] = tw[i] | (on[i] & t);
            th[i + 1] = th[i] | (tw[i] & t); four[i + 1] = four[i] | (th[i] & t);
        }
        selectRows(17, 0, 0, {}, {}, {});
        if (options.empty()) return;
        passed++;
        int maxSz = 0; for (U x : options) maxSz = max(maxSz, popcount(x));
        int maxG = maxSz - 10;
        if (maxG * 7 < 6) return;
        bool ok = (maxG >= 6);
        if (!ok) {
            sort(options.begin(), options.end(), [](U a, U b) { return popcount(a) < popcount(b); });
            ok = pack(options.size(), 6, 7);
        }
        if (ok) {
            packed++;
            lock_guard lk(outMtx);
            for (int i = 0; i < 17; i++) cout << rows[i] << (i == 16 ? '\n' : ' ');
            cout.flush();
        }
    }

    void visit(int n, int weight, int high, int start, U ties, const Pool& pool) {
        int left = 17 - n, deficit = 0; U required = 0;
        for (int j = 0; j < 11; j++) {
            int nh = 8 - columns[j];
            if (nh > left) return;
            if (nh == left) required |= 1u << j;
            if (nh > 0) deficit += nh;
        }
        if (deficit > weight) return;
        if (n == 17) { complete(); return; }
        int low = max(4, (weight + left - 1) / left);
        high = min(high, weight - 4 * (left - 1));
        for (int d = high; d >= low; d--) {
            int begin = (n && d == popcount(rows[n - 1])) ? start : 0;
            for (int w = begin >> 6; w < W; w++) {
                uint64_t bits = pool[d][w] & canon[ties][d][w];
                if (required) bits &= containing[required][d][w];
                if (w == (begin >> 6)) bits &= ~0ULL << (begin & 63);
                for (; bits; bits &= bits - 1) {
                    int k = (w << 6) + countr_zero(bits);
                    U m = masks[d][k];
                    rows[n] = m;
                    Pool next;
                    int upper = min(7, min(d, weight - d - 4 * (left - 2)));
                    for (int v = 4; v <= upper; v++) next[v] = pool[v];
                    for (int i = 0; i < n; i++) {
                        U c = m & rows[i]; if (popcount(c) < 4) continue;
                        for (int v = 4; v <= upper; v++) for (int j = 0; j < W; j++) next[v][j] &= avoid4[c][v][j];
                    }
                    for (U b = m; b; b &= b - 1) columns[countr_zero(b)]++;
                    visit(n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), next);
                    for (U b = m; b; b &= b - 1) columns[countr_zero(b)]--;
                }
            }
        }
    }
};

struct Task { U r[4]; int w, high, start; U ties; Pool pool; };
vector<Task> tasks;
U pR[4];
void collect(int n, int weight, int high, int start, U ties, const Pool& pool) {
    if (n == 4) { Task t; copy(pR, pR + 4, t.r); t.w = weight; t.high = high; t.start = start; t.ties = ties; t.pool = pool; tasks.push_back(t); return; }
    int left = 17 - n, low = max(4, (weight + left - 1) / left);
    high = min(high, weight - 4 * (left - 1));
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
                for (int i = 0; i < n; i++) {
                    U c = m & pR[i]; if (popcount(c) < 4) continue;
                    for (int v = 4; v <= upper; v++) for (int j = 0; j < W; j++) next[v][j] &= avoid4[c][v][j];
                }
                collect(n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), next);
            }
        }
    }
}

void runCase(int p, U r0, U r1, U initTies) {
    tasks.clear();
    pR[0] = r0; pR[1] = r1;
    Pool pool = avoid4[r0 & r1];
    collect(2, 110 - 14, 7, 0, initTies, pool);
    atomic<size_t> nxt{0};
    vector<Worker> ws(10);
    vector<thread> ths;
    for (int t = 0; t < 10; t++) {
        ths.emplace_back([&, t]() {
            auto& wk = ws[t];
            while (true) {
                size_t i = nxt.fetch_add(1, memory_order_relaxed);
                if (i >= tasks.size()) break;
                const auto& tk = tasks[i];
                copy(tk.r, tk.r + 4, wk.rows);
                fill(wk.columns, wk.columns + 11, 0);
                for (U r : tk.r) for (U b = r; b; b &= b - 1) wk.columns[countr_zero(b)]++;
                wk.visit(4, tk.w, tk.high, tk.start, tk.ties, tk.pool);
            }
        });
    }
    for (auto& th : ths) th.join();
    long long tl = 0, ts = 0, tp = 0;
    for (auto& wk : ws) { tl += wk.leaves; ts += wk.passed; tp += wk.packed; }
    cerr << "m7 pair==" << p << " tasks=" << tasks.size() << " leaves=" << tl << " supports=" << ts << " packed=" << tp << endl;
}

int main() {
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
        }
    }
    // Case p == 7: r0=r1=0x07f (bits 0..6), ties {0..6}, {7..10}
    runCase(7, 0x07f, 0x07f, 0x07e | 0x700);
    // Case p == 6: r0=0x07f, r1=0x0bf (bits 0..5, 7), ties {0..5}, {6}, {7}, {8..10}
    runCase(6, 0x07f, 0x0bf, 0x03e | 0x600);
}
