// Exhaustive sweep of all symmetric Cayley graphs on Z_49 and Z_7 x Z_7
// for R(B_5, B_20) at N = 49:
//   - Red edge (0, x) for x in S: |S & (S + x)| <= 4
//   - Blue edge (0, y) for y not in S, y != 0: |C & (C + y)| <= 19, where C = (G \ {0}) \ S.
// Since S = -S and |G| = 49 is odd, S is a union of k pairs from 24 inverse pairs -> degree d = 2k.
// Checking all 2^24 subsets for both Z_49 and Z_7 x Z_7 takes ~1 second on 11 cores!
#include <algorithm>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;

struct Group49 {
    string name;
    int add[49][49];
    int neg[49];
    int pairA[24], pairB[24];
    uint64_t pairMask[24];
    uint64_t shiftTable[49][24]; // bitmask of (pair_i + x) for x in 0..48
};

Group49 makeZ49() {
    Group49 g;
    g.name = "Z_49";
    for (int a = 0; a < 49; a++) {
        g.neg[a] = (49 - a) % 49;
        for (int b = 0; b < 49; b++) g.add[a][b] = (a + b) % 49;
    }
    int idx = 0;
    for (int x = 1; x <= 24; x++) {
        g.pairA[idx] = x;
        g.pairB[idx] = 49 - x;
        g.pairMask[idx] = (1ULL << x) | (1ULL << (49 - x));
        idx++;
    }
    return g;
}

Group49 makeZ7xZ7() {
    Group49 g;
    g.name = "Z_7xZ_7";
    for (int a = 0; a < 49; a++) {
        int a1 = a / 7, a2 = a % 7;
        g.neg[a] = ((7 - a1) % 7) * 7 + ((7 - a2) % 7);
        for (int b = 0; b < 49; b++) {
            int b1 = b / 7, b2 = b % 7;
            g.add[a][b] = ((a1 + b1) % 7) * 7 + ((a2 + b2) % 7);
        }
    }
    int idx = 0;
    bool seen[49]{};
    seen[0] = true;
    for (int x = 1; x < 49; x++) {
        if (seen[x]) continue;
        int y = g.neg[x];
        seen[x] = seen[y] = true;
        g.pairA[idx] = x;
        g.pairB[idx] = y;
        g.pairMask[idx] = (1ULL << x) | (1ULL << y);
        idx++;
    }
    return g;
}

void sweepGroup(const Group49& g, int nThreads) {
    // Precompute for every x in 1..48: shifted mask map for low 12 pairs and high 12 pairs?
    // Even simpler: precompute S mask from 24-bit p via two 12-bit lookup tables!
    // Wait: we only need k in {8, 9, 10, 11, 12, 13} (degrees 16..26, total ~11M masks out of 16.7M).
    // Even faster: precompute for each x in 0..48 the 49-bit permutation?
    // For Z_49, shift by x is just rotate! For general Group49, precompute 12-bit table?
    // Actually, for a candidate S of size 2k (<= 26), we can compute red_cn[y] for all y in 1..48
    // in O(d^2) or using bitsets:
    // Notice: if S is a 49-bit mask, for each x in S, (S + x) is a 49-bit mask!
    // Even better: for each i in 0..23, let M_i be the 49-bit mask of pair_i.
    // Wait: for each x in 1..48, we can precompute a 12-bit -> 49-bit table? 49 * 4096 * 8 = 1.6 MB -> fits in L2 cache!
    static uint64_t loTab[49][4096], hiTab[49][4096];
    for (int x = 0; x < 49; x++) {
        for (int m = 0; m < 4096; m++) {
            uint64_t vLo = 0, vHi = 0;
            for (int b = 0; b < 12; b++) {
                if (m & (1 << b)) {
                    vLo |= (1ULL << g.add[g.pairA[b]][x]) | (1ULL << g.add[g.pairB[b]][x]);
                    vHi |= (1ULL << g.add[g.pairA[b + 12]][x]) | (1ULL << g.add[g.pairB[b + 12]][x]);
                }
            }
            loTab[x][m] = vLo;
            hiTab[x][m] = vHi;
        }
    }

    const uint64_t ALL_NONZERO = ((1ULL << 49) - 1) ^ 1ULL;
    // Note: in a Cayley graph, |C & (C + y)| for y != 0 (y not in S):
    // Since S = -S and 0 not in S:
    // |C & (C + y)| = |(V\{0}\S) & (V\{y}\(S+y))| = 47 - 2|S| + |S & (S + y)|!
    // Wait: let's double check that identity!
    // For y not in S (y != 0):
    //   0 is not in S, and y is not in S (so 0 is not in S+y because S=-S -> -y not in S).
    //   So S and (S+y) are both subsets of V \ {0, y}? Wait:
    //   Does 0 belong to S+y? 0 = s + y <=> s = -y. Since y not in S and S=-S, -y not in S! So 0 not in S+y!
    //   Does y belong to S? No, y not in S!
    //   So S and (S+y) are BOTH subsets of U = V \ {0, y} (which has size 47)!
    //   Therefore:
    //     |C & (C + y)| = |U \ (S union (S+y))| = 47 - |S| - |S+y| + |S & (S+y)| = 47 - 2d + |S & (S+y)|!!
    //   So blue condition |C & (C+y)| <= 19  <=>  |S & (S+y)| <= 2d - 28!!
    //   AND red condition (y in S): |S & (S+y)| <= 4!!
    //   WAIT A SECOND! That means we ONLY need to check pairA[i] (24 elements, since pairB[i] = -pairA[i] has identical count!)!

    atomic<int> bestCost{1000000};
    atomic<uint32_t> bestMask{0};
    atomic<long long> totalChecked{0};
    mutex mtx;

    vector<thread> ths;
    for (int t = 0; t < nThreads; t++) {
        ths.emplace_back([&, t]() {
            int localBest = 1000000;
            uint32_t localMask = 0;
            long long checked = 0;
            uint32_t total = 1u << 24;
            uint32_t chunk = (total + nThreads - 1) / nThreads;
            uint32_t lo = t * chunk, hi = min(total, lo + chunk);
            for (uint32_t p = lo; p < hi; p++) {
                int k = popcount(p);
                if (k < 8 || k > 13) continue; // d in {16, 18, 20, 22, 24, 26}
                int d = 2 * k;
                int blueMaxRedCN = 2 * d - 28; // |S & (S+y)| <= 2d - 28
                uint32_t pLo = p & 4095u, pHi = p >> 12;
                uint64_t S = loTab[0][pLo] | hiTab[0][pHi];
                int cost = 0;
                for (int i = 0; i < 24; i++) {
                    int x = g.pairA[i];
                    uint64_t Sx = loTab[x][pLo] | hiTab[x][pHi];
                    int cn = popcount(S & Sx);
                    if (p & (1u << i)) {
                        if (cn > 4) cost += (cn - 4);
                    } else {
                        if (cn > blueMaxRedCN) cost += (cn - blueMaxRedCN);
                    }
                    if (cost >= localBest) break;
                }
                checked++;
                if (cost < localBest) {
                    localBest = cost;
                    localMask = p;
                    int prev = bestCost.load(memory_order_relaxed);
                    while (cost < prev && !bestCost.compare_exchange_weak(prev, cost)) {}
                    if (cost == 0) {
                        lock_guard lk(mtx);
                        cout << "FOUND WITNESS in " << g.name << "! p=" << p << " d=" << d << endl;
                    }
                }
            }
            totalChecked += checked;
            lock_guard lk(mtx);
            if (localBest <= bestCost.load()) {
                if (localBest < bestCost.load() || bestMask.load() == 0) {
                    bestCost.store(localBest);
                    bestMask.store(localMask);
                }
            }
        });
    }
    for (auto& th : ths) th.join();

    uint32_t bm = bestMask.load();
    int d = 2 * popcount(bm);
    cout << g.name << ": checked=" << totalChecked.load()
         << " best_half_excess=" << bestCost.load()
         << " (d=" << d << ", mask=" << bm << ")" << endl;
    // Print detailed red/blue max CN for bestMask
    uint32_t pLo = bm & 4095u, pHi = bm >> 12;
    uint64_t S = loTab[0][pLo] | hiTab[0][pHi];
    int maxR = 0, maxB = 0, badR = 0, badB = 0;
    for (int i = 0; i < 24; i++) {
        int x = g.pairA[i];
        uint64_t Sx = loTab[x][pLo] | hiTab[x][pHi];
        int cn = popcount(S & Sx);
        if (bm & (1u << i)) {
            maxR = max(maxR, cn);
            if (cn > 4) badR++;
        } else {
            int bcn = 47 - 2 * d + cn;
            maxB = max(maxB, bcn);
            if (bcn > 19) badB++;
        }
    }
    cout << "  best details: maxRedCN=" << maxR << " (badPairs=" << badR
         << "), maxBlueCN=" << maxB << " (badPairs=" << badB << ")" << endl;
}

int main() {
    auto g1 = makeZ49();
    sweepGroup(g1, 10);
    auto g2 = makeZ7xZ7();
    sweepGroup(g2, 10);
    return 0;
}
