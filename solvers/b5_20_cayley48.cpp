// Exhaustive sweep of all 2^24 symmetric Cayley graphs on Z_48 for R(B_5, B_20)!
// Takes ~0.3 seconds on 10 cores — reveals the exact algebraic structure of 48-vertex witnesses!
#include <algorithm>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;

int main() {
    // Elements 1..23 pair with 48-x (23 pairs); element 24 is self-inverse (bit 23).
    static uint64_t loTab[48][4096], hiTab[48][4096];
    for (int x = 0; x < 48; x++) {
        for (int m = 0; m < 4096; m++) {
            uint64_t vLo = 0, vHi = 0;
            for (int b = 0; b < 12; b++) {
                if (m & (1 << b)) {
                    int a = b + 1;
                    vLo |= (1ULL << ((a + x) % 48)) | (1ULL << ((48 - a + x) % 48));
                }
                if (m & (1 << b)) {
                    int a = b + 13;
                    if (a < 24) vHi |= (1ULL << ((a + x) % 48)) | (1ULL << ((48 - a + x) % 48));
                    else vHi |= (1ULL << ((24 + x) % 48));
                }
            }
            loTab[x][m] = vLo;
            hiTab[x][m] = vHi;
        }
    }

    atomic<int> bestCost{1000000};
    atomic<uint32_t> bestMask{0};
    atomic<long long> witnessCnt{0};
    mutex mtx;
    int nThreads = 10;
    vector<thread> ths;
    for (int t = 0; t < nThreads; t++) {
        ths.emplace_back([&, t]() {
            int localBest = 1000000;
            uint32_t localMask = 0;
            uint32_t total = 1u << 24;
            uint32_t chunk = (total + nThreads - 1) / nThreads;
            uint32_t lo = t * chunk, hi = min(total, lo + chunk);
            for (uint32_t p = lo; p < hi; p++) {
                int has24 = (p >> 23) & 1;
                int d = 2 * popcount(p & ((1u << 23) - 1)) + has24;
                if (d < 15 || d > 25) continue;
                // Blue condition for y not in S (y != 0):
                // |C & (C+y)| = 46 - 2d + |S & (S+y)| <= 19  <=>  |S & (S+y)| <= 2d - 27!
                int blueCap = 2 * d - 27;
                uint32_t pLo = p & 4095u, pHi = p >> 12;
                uint64_t S = loTab[0][pLo] | hiTab[0][pHi];
                int cost = 0;
                for (int i = 0; i < 24; i++) {
                    int x = i + 1;
                    int mult = (x == 24) ? 1 : 2;
                    uint64_t Sx = loTab[x][pLo] | hiTab[x][pHi];
                    int cn = popcount(S & Sx);
                    if (p & (1u << i)) {
                        if (cn > 4) cost += mult * (cn - 4);
                    } else {
                        if (cn > blueCap) cost += mult * (cn - blueCap);
                    }
                    if (cost > localBest) break;
                }
                if (cost <= localBest) {
                    if (cost < localBest) { localBest = cost; localMask = p; }
                    if (cost == 0) {
                        witnessCnt++;
                        lock_guard lk(mtx);
                        if (witnessCnt <= 5) {
                            cout << "WITNESS Z_48! d=" << d << " mask=" << p << " S={";
                            for (int x = 1; x < 48; x++) if ((S >> x) & 1ULL) cout << x << " ";
                            cout << "}" << endl;
                        }
                    }
                }
            }
            lock_guard lk(mtx);
            if (localBest < bestCost.load()) {
                bestCost.store(localBest);
                bestMask.store(localMask);
            }
        });
    }
    for (auto& th : ths) th.join();
    uint32_t bm = bestMask.load();
    int d = 2 * popcount(bm & ((1u << 23) - 1)) + ((bm >> 23) & 1);
    cout << "Z_48 DONE: witnesses=" << witnessCnt.load()
         << " best_vertex_excess=" << bestCost.load() << " (d=" << d << ", mask=" << bm << ")" << endl;
    return 0;
}
