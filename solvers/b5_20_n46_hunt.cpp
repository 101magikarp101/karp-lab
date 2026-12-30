// Comprehensive N=46 (and N=47) hunt for R(B_5, B_20):
// 1. Exhaustive Cayley sweep on Z_46 (2^23) and Z_47 (2^23)
// 2. Fast steepest-descent Block-Tabu on:
//    - 2-block C23x2 (N=46)
//    - 2-block D23 (N=46)
//    - 3-block C15x3 + 1 (Z_3-apex, Z_5-apex, and free-apex) (N=46)
//    - 5-block C9x5 + 1 (N=46)
//    - 4-block C11x4 + 2 (N=46)
//    - 2-block C22x2 + 2 (N=46)
//    - 3-block C15x3 + 2 (N=47)
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <vector>

using namespace std;

static constexpr int MAX_R = 4;
static constexpr int MAX_B = 19;

struct OrbitLayout {
    int N;
    int nBits;
    vector<vector<pair<int,int>>> bitEdges; // bit -> list of (u,v) with u < v
    vector<uint64_t> bitMask[64];           // bitMask[u][bit] = mask of v toggled by bit
    // Actually store per bit: list of (u, xorMask_for_u)
    vector<vector<pair<int, uint64_t>>> bitXor;

    void finalize() {
        nBits = (int)bitEdges.size();
        bitXor.assign(nBits, {});
        for (int b = 0; b < nBits; b++) {
            uint64_t m[64] = {};
            for (auto [u, v] : bitEdges[b]) {
                m[u] |= (1ULL << v);
                m[v] |= (1ULL << u);
            }
            for (int u = 0; u < N; u++) {
                if (m[u]) bitXor[b].push_back({u, m[u]});
            }
        }
    }
};

// Build K blocks of size M (circulant or dihedral) + A apexes.
// apexMode: 0 = block-uniform (each apex connects uniformly to each block),
//           1 = Z_step symmetric (apex connects to cosets of size M/step),
//           2 = completely free (each apex-vertex edge is its own bit)
OrbitLayout makeBlockLayout(int K, int M, int A, bool dihedral, int apexMode = 0, int apexStep = 1) {
    OrbitLayout L;
    L.N = K * M + A;
    // Intra-block orbits
    for (int b = 0; b < K; b++) {
        for (int d = 1; d <= M / 2; d++) {
            vector<pair<int,int>> es;
            for (int x = 0; x < M; x++) {
                int y = (x + d) % M;
                int u = b * M + x, v = b * M + y;
                if (u > v) swap(u, v);
                es.push_back({u, v});
            }
            sort(es.begin(), es.end());
            es.erase(unique(es.begin(), es.end()), es.end());
            L.bitEdges.push_back(es);
        }
    }
    // Inter-block orbits
    for (int b1 = 0; b1 < K; b1++) {
        for (int b2 = b1 + 1; b2 < K; b2++) {
            for (int d = 0; d < M; d++) {
                vector<pair<int,int>> es;
                for (int x = 0; x < M; x++) {
                    int y = dihedral ? ((d - x + M) % M) : ((x + d) % M);
                    int u = b1 * M + x, v = b2 * M + y;
                    if (u > v) swap(u, v);
                    es.push_back({u, v});
                }
                sort(es.begin(), es.end());
                es.erase(unique(es.begin(), es.end()), es.end());
                L.bitEdges.push_back(es);
            }
        }
    }
    // Apex-to-block
    for (int a = 0; a < A; a++) {
        int au = K * M + a;
        if (apexMode == 0) {
            for (int b = 0; b < K; b++) {
                vector<pair<int,int>> es;
                for (int x = 0; x < M; x++) es.push_back({b * M + x, au});
                L.bitEdges.push_back(es);
            }
        } else if (apexMode == 1) {
            // Connect to residue classes mod apexStep
            for (int b = 0; b < K; b++) {
                for (int r = 0; r < apexStep; r++) {
                    vector<pair<int,int>> es;
                    for (int x = r; x < M; x += apexStep) es.push_back({b * M + x, au});
                    L.bitEdges.push_back(es);
                }
            }
        } else {
            for (int v = 0; v < K * M; v++) {
                L.bitEdges.push_back({{v, au}});
            }
        }
    }
    // Apex-to-apex
    for (int a1 = 0; a1 < A; a1++) {
        for (int a2 = a1 + 1; a2 < A; a2++) {
            L.bitEdges.push_back({{K * M + a1, K * M + a2}});
        }
    }
    L.finalize();
    return L;
}

static inline int evalAdj(const uint64_t* adj, int N) {
    uint64_t allMask = (1ULL << N) - 1;
    int deg[64];
    for (int i = 0; i < N; i++) deg[i] = __builtin_popcountll(adj[i]);
    int cost = 0;
    for (int i = 0; i < N; i++) {
        uint64_t ai = adj[i];
        int di = deg[i];
        uint64_t hi = allMask ^ ((1ULL << (i + 1)) - 1);
        // Red edges j > i
        uint64_t red = ai & hi;
        while (red) {
            int j = __builtin_ctzll(red);
            red &= red - 1;
            int cn = __builtin_popcountll(ai & adj[j]);
            if (cn > MAX_R) cost += (cn - MAX_R);
        }
        // Blue non-edges j > i
        uint64_t blue = (~ai) & hi;
        while (blue) {
            int j = __builtin_ctzll(blue);
            blue &= blue - 1;
            int cn = __builtin_popcountll(ai & adj[j]);
            int bcn = (N - 2) - di - deg[j] + cn;
            if (bcn > MAX_B) cost += (bcn - MAX_B);
        }
    }
    return cost;
}

static inline void toggleBit(uint64_t* adj, const OrbitLayout& L, int b) {
    for (auto [u, m] : L.bitXor[b]) adj[u] ^= m;
}

void saveAdj(const string& path, const uint64_t* adj, int N) {
    ofstream out(path);
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) out << ((adj[i] >> j) & 1ULL);
        out << '\n';
    }
}

void exhaustiveCayley(int N) {
    int H = N / 2; // bits 0..H-1 correspond to distances 1..H
    uint64_t total = 1ULL << H;
    int nThreads = 10;
    atomic<int> bestCost(1e9);
    atomic<uint64_t> bestMask(0);
    auto t0 = chrono::steady_clock::now();

    vector<thread> ths;
    for (int tid = 0; tid < nThreads; tid++) {
        ths.emplace_back([&, tid]() {
            uint64_t lo = (total * tid) / nThreads;
            uint64_t hi = (total * (tid + 1)) / nThreads;
            uint64_t allMask = (1ULL << N) - 1;
            int localBest = 1e9;
            uint64_t localMask = 0;
            for (uint64_t mask = lo; mask < hi; mask++) {
                // Build row 0
                uint64_t r0 = 0;
                for (int d = 1; d <= H; d++) {
                    if ((mask >> (d - 1)) & 1ULL) {
                        r0 |= (1ULL << d) | (1ULL << (N - d));
                    }
                }
                int deg = __builtin_popcountll(r0);
                if (deg < 14 || deg > 25) continue;
                int vcost = 0;
                // Only check d = 1..H
                for (int d = 1; d <= H; d++) {
                    uint64_t rd = ((r0 << d) | (r0 >> (N - d))) & allMask;
                    int cn = __builtin_popcountll(r0 & rd);
                    int mult = (2 * d == N) ? 1 : 2;
                    if ((r0 >> d) & 1ULL) {
                        if (cn > MAX_R) vcost += mult * (cn - MAX_R);
                    } else {
                        int bcn = (N - 2) - 2 * deg + cn;
                        if (bcn > MAX_B) vcost += mult * (bcn - MAX_B);
                    }
                    if (vcost >= localBest) break;
                }
                if (vcost < localBest) {
                    localBest = vcost;
                    localMask = mask;
                    int cur = bestCost.load();
                    while (localBest < cur && !bestCost.compare_exchange_weak(cur, localBest)) {}
                    if (localBest == bestCost.load()) bestMask.store(localMask);
                }
            }
        });
    }
    for (auto& th : ths) th.join();
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[Exhaustive Cayley Z_" << N << "] checked " << total << " in " << dt
         << "s -> best vertex_excess=" << bestCost.load() << " (total=" << (bestCost.load() * N / 2) << ")" << endl;
}

void runBlockTabu(const string& label, const OrbitLayout& L, double seconds, const string& outPath) {
    int nThreads = 10;
    atomic<int> globalBest(1e9);
    atomic<bool> stop(false);
    mutex ioMtx;
    auto t0 = chrono::steady_clock::now();

    vector<thread> ths;
    for (int tid = 0; tid < nThreads; tid++) {
        ths.emplace_back([&, tid]() {
            mt19937_64 rng(0x9e3779b97f4a7c15ULL * (tid + 1) ^ (uint64_t)chrono::steady_clock::now().time_since_epoch().count());
            int nBits = L.nBits;
            vector<int> tabu(nBits, 0);
            int iter = 0;
            while (!stop.load(memory_order_relaxed)) {
                // Random restart targeting ~37% density
                uint64_t adj[64] = {};
                vector<uint8_t> bits(nBits, 0);
                for (int b = 0; b < nBits; b++) {
                    if ((rng() % 100) < 37) {
                        bits[b] = 1;
                        toggleBit(adj, L, b);
                    }
                }
                fill(tabu.begin(), tabu.end(), 0);
                int curCost = evalAdj(adj, L.N);
                int restartBest = curCost;
                int noImprove = 0;
                int maxNoImprove = max(120, nBits * 3);

                while (noImprove < maxNoImprove && !stop.load(memory_order_relaxed)) {
                    iter++;
                    int bestB = -1;
                    int bestC = 1e9;
                    int ties = 0;
                    for (int b = 0; b < nBits; b++) {
                        toggleBit(adj, L, b);
                        int c = evalAdj(adj, L.N);
                        toggleBit(adj, L, b);
                        bool isTabu = (tabu[b] > iter);
                        if (isTabu && c >= restartBest) continue;
                        if (c < bestC) {
                            bestC = c; bestB = b; ties = 1;
                        } else if (c == bestC) {
                            ties++;
                            if ((int)(rng() % ties) == 0) bestB = b;
                        }
                    }
                    if (bestB < 0) break;
                    toggleBit(adj, L, bestB);
                    bits[bestB] ^= 1;
                    curCost = bestC;
                    tabu[bestB] = iter + 4 + (int)(rng() % max(5, nBits / 4));

                    if (curCost < restartBest) {
                        restartBest = curCost;
                        noImprove = 0;
                        int gb = globalBest.load(memory_order_relaxed);
                        if (curCost < gb) {
                            lock_guard<mutex> lk(ioMtx);
                            if (curCost < globalBest.load()) {
                                globalBest.store(curCost);
                                saveAdj(outPath, adj, L.N);
                                double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                                cout << "[" << label << " t=" << tid << " " << dt << "s] NEW BEST=" << curCost << endl;
                                if (curCost == 0) stop.store(true);
                            }
                        }
                    } else {
                        noImprove++;
                    }
                    if ((iter & 15) == 0) {
                        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                        if (dt >= seconds) { stop.store(true); break; }
                    }
                }
            }
        });
    }
    for (auto& th : ths) th.join();
    cout << "=== " << label << " DONE best=" << globalBest.load() << " (nBits=" << L.nBits << ") ===" << endl;
}

int main() {
    exhaustiveCayley(46);
    exhaustiveCayley(47);

    // N = 46 hunt!
    runBlockTabu("3xC15+1 uniform (N=46)",   makeBlockLayout(3, 15, 1, false, 0),    6, "runs/b5_20/n46_3c15_u.txt");
    runBlockTabu("3xC15+1 Z5-apex (N=46)",   makeBlockLayout(3, 15, 1, false, 1, 3), 8, "runs/b5_20/n46_3c15_z5.txt");
    runBlockTabu("3xC15+1 Z3-apex (N=46)",   makeBlockLayout(3, 15, 1, false, 1, 5), 8, "runs/b5_20/n46_3c15_z3.txt");
    runBlockTabu("3xC15+1 FREE-apex (N=46)", makeBlockLayout(3, 15, 1, false, 2),   10, "runs/b5_20/n46_3c15_free.txt");
    runBlockTabu("5xC9+1 uniform (N=46)",    makeBlockLayout(5, 9,  1, false, 0),    8, "runs/b5_20/n46_5c9_u.txt");
    runBlockTabu("4xC11+2 uniform (N=46)",   makeBlockLayout(4, 11, 2, false, 0),    8, "runs/b5_20/n46_4c11_2.txt");
    runBlockTabu("2xC22+2 uniform (N=46)",   makeBlockLayout(2, 22, 2, false, 0),    8, "runs/b5_20/n46_2c22_2.txt");
    runBlockTabu("2xC23 deep (N=46)",        makeBlockLayout(2, 23, 0, false, 0),   12, "runs/b5_20/n46_2c23.txt");
    runBlockTabu("2xD23 deep (N=46)",        makeBlockLayout(2, 23, 0, true,  0),   12, "runs/b5_20/n46_2d23.txt");
    return 0;
}
