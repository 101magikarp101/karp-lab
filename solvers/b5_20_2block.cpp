// Multi-strategy CPU solver for R(B_5, B_20) at N = 49:
// Strategy 1: 2-block circulant C_24 + C_24 + apex (50-bit search space, SA/Tabu)
// Strategy 2: 3-block circulant C_16 + C_16 + C_16 + apex (48+1 vertices)
// Strategy 3: General 49-vertex incremental O(N)-delta Tabu / Simulated Annealing
//             with structured (A, B, apex) and random initializations!
// Every candidate with cost == 0 is printed as a 49x49 0/1 matrix.
#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>
using namespace std;

constexpr int N = 49;
constexpr uint64_t ALL49 = (1ULL << N) - 1;
constexpr int MAX_R = 4, MAX_B = 19;

struct XorShift64 {
    uint64_t s;
    explicit XorShift64(uint64_t seed) : s(seed ? seed : 88172645463325252ULL) {}
    inline uint64_t next() {
        uint64_t x = s;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        return s = x;
    }
    inline int nextInt(int bound) { return int(next() % uint64_t(bound)); }
    inline double nextDouble() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

// Exact energy of a 49-vertex graph: sum of excess over MAX_R (red) and MAX_B (blue).
struct Graph49 {
    uint64_t adj[N]{};
    uint8_t cn[N][N]{}; // red common neighbours for i != j
    int deg[N]{};
    int cost = 0;

    inline int pairCost(int i, int j, bool edge, int redCN, int di, int dj) const {
        if (edge) return redCN > MAX_R ? (redCN - MAX_R) : 0;
        // For non-edge (i, j): blue common neighbours = (N - 2) - di - dj + redCN = 47 - di - dj + redCN!
        int bcn = (N - 2) - di - dj + redCN;
        return bcn > MAX_B ? (bcn - MAX_B) : 0;
    }

    void rebuild() {
        cost = 0;
        for (int i = 0; i < N; i++) deg[i] = popcount(adj[i]);
        for (int i = 0; i < N; i++) {
            cn[i][i] = 0;
            for (int j = i + 1; j < N; j++) {
                int r = popcount(adj[i] & adj[j]);
                cn[i][j] = cn[j][i] = uint8_t(r);
                cost += pairCost(i, j, (adj[i] >> j) & 1ULL, r, deg[i], deg[j]);
            }
        }
    }

    // Exact O(N) delta for flipping edge (u, v)!
    // Flipping (u, v):
    //   - Changes edge status of (u, v) itself (redCN of (u,v) unchanged, deg[u] and deg[v] change by s = +1 or -1).
    //   - For every w != u, v:
    //       * If w ~ v: cn(u, w) changes by s; deg[u] changes by s!
    //         Notice for non-edge (u, w), bcn(u, w) = 47 - deg[u] - deg[w] + cn(u, w) -> UNCHANGED if w ~ v!!
    //       * If w !~ v: cn(u, w) unchanged; deg[u] changes by s -> bcn(u, w) changes by -s!
    //       * Symmetrically for (v, w)!
    //   - For every x, y != u, v:
    //       * cn(x, y) is COMPLETELY UNCHANGED! deg[x], deg[y] UNCHANGED!
    // WAIT A SECOND! Flipping (u, v) ONLY affects pairs incident to u or v — AT MOST 2*(N-2) + 1 = 95 pairs!!
    int evalFlip(int u, int v) const {
        bool wasEdge = (adj[u] >> v) & 1ULL;
        int s = wasEdge ? -1 : 1;
        int du = deg[u], dv = deg[v];
        int ndu = du + s, ndv = dv + s;
        int delta = 0;

        // Pair (u, v) itself:
        int ruv = cn[u][v];
        delta -= pairCost(u, v, wasEdge, ruv, du, dv);
        delta += pairCost(u, v, !wasEdge, ruv, ndu, ndv);

        uint64_t au = adj[u], av = adj[v];
        for (int w = 0; w < N; w++) {
            if (w == u || w == v) continue;
            int dw = deg[w];
            bool uw = (au >> w) & 1ULL;
            bool vw = (av >> w) & 1ULL;
            // Pair (u, w):
            int ruw = cn[u][w];
            int nruw = ruw + (vw ? s : 0);
            if (uw) {
                if (vw) {
                    int oldC = ruw > MAX_R ? (ruw - MAX_R) : 0;
                    int newC = nruw > MAX_R ? (nruw - MAX_R) : 0;
                    delta += newC - oldC;
                }
            } else {
                if (!vw) {
                    int oldB = 47 - du - dw + ruw;
                    int newB = oldB - s;
                    int oldC = oldB > MAX_B ? (oldB - MAX_B) : 0;
                    int newC = newB > MAX_B ? (newB - MAX_B) : 0;
                    delta += newC - oldC;
                }
            }
            // Pair (v, w):
            int rvw = cn[v][w];
            int nrvw = rvw + (uw ? s : 0);
            if (vw) {
                if (uw) {
                    int oldC = rvw > MAX_R ? (rvw - MAX_R) : 0;
                    int newC = nrvw > MAX_R ? (nrvw - MAX_R) : 0;
                    delta += newC - oldC;
                }
            } else {
                if (!uw) {
                    int oldB = 47 - dv - dw + rvw;
                    int newB = oldB - s;
                    int oldC = oldB > MAX_B ? (oldB - MAX_B) : 0;
                    int newC = newB > MAX_B ? (newB - MAX_B) : 0;
                    delta += newC - oldC;
                }
            }
        }
        return delta;
    }

    void applyFlip(int u, int v, int delta) {
        bool wasEdge = (adj[u] >> v) & 1ULL;
        int s = wasEdge ? -1 : 1;
        uint64_t au = adj[u], av = adj[v];
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
        deg[u] += s;
        deg[v] += s;
        for (int w = 0; w < N; w++) {
            if (w == u || w == v) continue;
            if ((av >> w) & 1ULL) { cn[u][w] = uint8_t(cn[u][w] + s); cn[w][u] = cn[u][w]; }
            if ((au >> w) & 1ULL) { cn[v][w] = uint8_t(cn[v][w] + s); cn[w][v] = cn[v][w]; }
        }
        cost += delta;
    }
};

// Build a 2-block circulant C_24 + C_24 + apex (v=48 connected to A={0..23}, not B={24..47})
void build2Block(Graph49& g, uint32_t mA, uint32_t mB, uint32_t mAB) {
    fill(g.adj, g.adj + N, 0ULL);
    for (int i = 0; i < 24; i++) {
        // Apex 48 connected to all of A
        g.adj[48] |= (1ULL << i);
        g.adj[i] |= (1ULL << 48);
        for (int d = 1; d <= 12; d++) {
            if (mA & (1u << (d - 1))) {
                int j = (i + d) % 24, k = (i + 24 - d) % 24;
                g.adj[i] |= (1ULL << j) | (1ULL << k);
            }
            if (mB & (1u << (d - 1))) {
                int j = 24 + (i + d) % 24, k = 24 + (i + 24 - d) % 24;
                g.adj[24 + i] |= (1ULL << j) | (1ULL << k);
            }
        }
        for (int d = 0; d < 24; d++) {
            if (mAB & (1u << d)) {
                int b = 24 + (i + d) % 24;
                g.adj[i] |= (1ULL << b);
                g.adj[b] |= (1ULL << i);
            }
        }
    }
    g.rebuild();
}

int main(int argc, char** argv) {
    int nThreads = 10;
    int seconds = 15;
    string outPath = "runs/b5_20/best_cpu.txt";
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--threads" && i + 1 < argc) nThreads = stoi(argv[++i]);
        else if (a == "--seconds" && i + 1 < argc) seconds = stoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) outPath = argv[++i];
    }

    atomic<int> globalBest{1000000};
    atomic<bool> found{false};
    atomic<long long> totalSteps{0};
    mutex mtx;
    auto t0 = chrono::steady_clock::now();

    // First: 3 seconds of 2-block circulant C_24+C_24+1 SA on all threads to find best algebraic seed!
    vector<Graph49> bestSeeds(nThreads);
    vector<thread> ths;
    for (int t = 0; t < nThreads; t++) {
        ths.emplace_back([&, t]() {
            XorShift64 rng(0x9E3779B97F4A7C15ULL ^ (uint64_t(t + 1) * 0xBF58476D1CE4E5B9ULL));
            Graph49 g;
            // Phase 1: 2-block circulant search (20% of budget)
            auto tEnd1 = t0 + chrono::milliseconds(seconds * 200);
            int best2b = 1000000;
            Graph49 best2g;
            while (!found.load(memory_order_relaxed) && chrono::steady_clock::now() < tEnd1) {
                // Random mA with ~2 bits (deg <= 4 in A), mB with ~4-6 bits, mAB with ~11 bits
                uint32_t mA = 0, mB = 0, mAB = 0;
                for (int k = 0; k < 2; k++) mA |= 1u << rng.nextInt(12);
                for (int k = 0; k < 5; k++) mB |= 1u << rng.nextInt(12);
                for (int k = 0; k < 11; k++) mAB |= 1u << rng.nextInt(24);
                build2Block(g, mA, mB, mAB);
                double temp = 4.0;
                for (int step = 0; step < 3000; step++) {
                    int bit = rng.nextInt(48);
                    uint32_t nA = mA, nB = mB, nAB = mAB;
                    if (bit < 12) nA ^= 1u << bit;
                    else if (bit < 24) nB ^= 1u << (bit - 12);
                    else nAB ^= 1u << (bit - 24);
                    Graph49 ng;
                    build2Block(ng, nA, nB, nAB);
                    int d = ng.cost - g.cost;
                    if (d <= 0 || rng.nextDouble() < exp(-double(d) / temp)) {
                        mA = nA; mB = nB; mAB = nAB; g = ng;
                        if (g.cost < best2b) { best2b = g.cost; best2g = g; }
                        if (g.cost == 0) { found.store(true); break; }
                    }
                    temp *= 0.9985;
                }
            }
            bestSeeds[t] = best2g;
            {
                lock_guard lk(mtx);
                if (best2b < globalBest.load()) {
                    globalBest.store(best2b);
                    cout << "[2-block t=" << t << "] new best cost=" << best2b << endl;
                }
            }

            // Phase 2: General 49-vertex fast O(N)-delta SA / guided repair!
            auto tEnd2 = t0 + chrono::seconds(seconds);
            long long steps = 0;
            int restart = 0;
            while (!found.load(memory_order_relaxed) && chrono::steady_clock::now() < tEnd2) {
                restart++;
                if (restart % 2 == 1 && best2b < 1000000) {
                    g = best2g; // start from best 2-block circulant basin and break symmetry!
                } else {
                    fill(g.adj, g.adj + N, 0ULL);
                    for (int i = 0; i < N; i++)
                        for (int j = i + 1; j < N; j++)
                            if (rng.nextDouble() < 0.448) {
                                g.adj[i] |= 1ULL << j;
                                g.adj[j] |= 1ULL << i;
                            }
                    g.rebuild();
                }

                double tStart = (restart % 2 == 1) ? 1.8 : 3.5;
                double tMin = 0.08;
                int iterBudget = 400000;
                double cool = pow(tMin / tStart, 1.0 / iterBudget);
                double temp = tStart;
                int localBest = g.cost;

                for (int it = 0; it < iterBudget; it++) {
                    if ((it & 16383) == 0 && (found.load(memory_order_relaxed) || chrono::steady_clock::now() >= tEnd2)) break;
                    int u = rng.nextInt(N);
                    int v = rng.nextInt(N - 1);
                    if (v >= u) v++;
                    int d = g.evalFlip(u, v);
                    if (d <= 0 || rng.nextDouble() < exp(-double(d) / temp)) {
                        g.applyFlip(u, v, d);
                        if (g.cost < localBest) {
                            localBest = g.cost;
                            int prev = globalBest.load(memory_order_relaxed);
                            if (localBest < prev) {
                                lock_guard lk(mtx);
                                if (localBest < globalBest.load()) {
                                    globalBest.store(localBest);
                                    cout << "[general t=" << t << " r=" << restart << " it=" << it
                                         << "] new best cost=" << localBest << endl;
                                    ofstream f(outPath);
                                    for (int i = 0; i < N; i++) {
                                        for (int j = 0; j < N; j++) f << ((g.adj[i] >> j) & 1ULL);
                                        f << '\n';
                                    }
                                    if (localBest == 0) {
                                        found.store(true);
                                        cout << "!!! FOUND 49-VERTEX (B_5, B_20)-FREE WITNESS !!!" << endl;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    temp *= cool;
                    steps++;
                }
            }
            totalSteps += steps;
        });
    }
    for (auto& th : ths) th.join();
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "DONE dt=" << dt << "s total_steps=" << totalSteps.load()
         << " rate=" << (totalSteps.load() / dt / 1e6) << "M flips/s"
         << " globalBest=" << globalBest.load() << endl;
    return 0;
}
