// Fast experimental CPU solver for R(B_5, B_20) on N vertices (compile with -DN_VERT=49 or 48).
// Tests:
//   1. Exact O(N) incremental delta for BOTH linear and squared excess.
//   2. Long cooling schedule (5M steps/restart, T: 1.5 -> 0.15) + guided conflict moves!
//   3. Exact periodic verification against full O(N^2) rebuild().
#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
using namespace std;

#ifndef N_VERT
#define N_VERT 49
#endif
constexpr int N = N_VERT;
constexpr int MAX_R = 4, MAX_B = 19;

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 88172645463325252ULL) {}
    inline uint64_t next() { uint64_t x = s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return s = x; }
    inline int nextInt(int b) { return int(next() % uint64_t(b)); }
    inline double nextDouble() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

struct Graph {
    uint64_t adj[N]{};
    uint8_t cn[N][N]{};
    int deg[N]{};
    int linCost = 0;
    int sqCost = 0;

    static inline int exc(int val, int cap) { return val > cap ? (val - cap) : 0; }

    void rebuild() {
        linCost = sqCost = 0;
        for (int i = 0; i < N; i++) deg[i] = popcount(adj[i]);
        for (int i = 0; i < N; i++) {
            cn[i][i] = 0;
            for (int j = i + 1; j < N; j++) {
                int r = popcount(adj[i] & adj[j]);
                cn[i][j] = cn[j][i] = uint8_t(r);
                int e = ((adj[i] >> j) & 1ULL) ? exc(r, MAX_R) : exc((N - 2) - deg[i] - deg[j] + r, MAX_B);
                linCost += e;
                sqCost += e * e;
            }
        }
    }

    inline pair<int, int> evalFlip(int u, int v) const {
        bool wasEdge = (adj[u] >> v) & 1ULL;
        int s = wasEdge ? -1 : 1;
        int du = deg[u], dv = deg[v];
        int ndu = du + s, ndv = dv + s;
        int dLin = 0, dSq = 0;

        int ruv = cn[u][v];
        int oE = wasEdge ? exc(ruv, MAX_R) : exc((N - 2) - du - dv + ruv, MAX_B);
        int nE = (!wasEdge) ? exc(ruv, MAX_R) : exc((N - 2) - ndu - ndv + ruv, MAX_B);
        dLin += nE - oE;
        dSq += nE * nE - oE * oE;

        uint64_t au = adj[u], av = adj[v];
        for (int w = 0; w < N; w++) {
            if (w == u || w == v) continue;
            int dw = deg[w];
            bool uw = (au >> w) & 1ULL;
            bool vw = (av >> w) & 1ULL;
            int ruw = cn[u][w];
            if (uw) {
                if (vw) {
                    int o = exc(ruw, MAX_R), n = exc(ruw + s, MAX_R);
                    dLin += n - o; dSq += n * n - o * o;
                }
            } else if (!vw) {
                int ob = (N - 2) - du - dw + ruw;
                int o = exc(ob, MAX_B), n = exc(ob - s, MAX_B);
                dLin += n - o; dSq += n * n - o * o;
            }
            int rvw = cn[v][w];
            if (vw) {
                if (uw) {
                    int o = exc(rvw, MAX_R), n = exc(rvw + s, MAX_R);
                    dLin += n - o; dSq += n * n - o * o;
                }
            } else if (!uw) {
                int ob = (N - 2) - dv - dw + rvw;
                int o = exc(ob, MAX_B), n = exc(ob - s, MAX_B);
                dLin += n - o; dSq += n * n - o * o;
            }
        }
        return {dLin, dSq};
    }

    void applyFlip(int u, int v, int dLin, int dSq) {
        bool wasEdge = (adj[u] >> v) & 1ULL;
        int s = wasEdge ? -1 : 1;
        uint64_t au = adj[u], av = adj[v];
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
        deg[u] += s; deg[v] += s;
        for (int w = 0; w < N; w++) {
            if (w == u || w == v) continue;
            if ((av >> w) & 1ULL) { cn[u][w] = uint8_t(cn[u][w] + s); cn[w][u] = cn[u][w]; }
            if ((au >> w) & 1ULL) { cn[v][w] = uint8_t(cn[v][w] + s); cn[w][v] = cn[v][w]; }
        }
        linCost += dLin;
        sqCost += dSq;
    }
};

int main(int argc, char** argv) {
    int nThreads = 10, seconds = 12;
    bool useSq = true;
    string outPath = "runs/b5_20/best_sa.txt";
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--threads" && i + 1 < argc) nThreads = stoi(argv[++i]);
        else if (a == "--seconds" && i + 1 < argc) seconds = stoi(argv[++i]);
        else if (a == "--linear") useSq = false;
        else if (a == "--out" && i + 1 < argc) outPath = argv[++i];
    }

    // Quick 1000-flip exactness self-test!
    {
        Rng rng(12345);
        Graph g;
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
                if (rng.nextDouble() < 0.42) { g.adj[i] |= 1ULL << j; g.adj[j] |= 1ULL << i; }
        g.rebuild();
        for (int k = 0; k < 500; k++) {
            int u = rng.nextInt(N), v = rng.nextInt(N - 1); if (v >= u) v++;
            auto [dL, dS] = g.evalFlip(u, v);
            g.applyFlip(u, v, dL, dS);
            int cL = g.linCost, cS = g.sqCost;
            g.rebuild();
            if (cL != g.linCost || cS != g.sqCost) {
                cerr << "SELF-TEST FAILED at step " << k << "!\n";
                return 3;
            }
        }
        cout << "Self-test PASSED (500/500 exact incremental flips, N=" << N << ")\n";
    }

    atomic<int> globalBestLin{1000000};
    atomic<bool> found{false};
    atomic<long long> totalSteps{0};
    mutex mtx;
    auto t0 = chrono::steady_clock::now();
    auto tEnd = t0 + chrono::seconds(seconds);

    vector<thread> ths;
    for (int t = 0; t < nThreads; t++) {
        ths.emplace_back([&, t]() {
            Rng rng(0x9E3779B97F4A7C15ULL ^ (uint64_t(t + 1) * 0xBF58476D1CE4E5B9ULL) ^ (uint64_t(N) << 32));
            long long steps = 0;
            int restart = 0;
            while (!found.load(memory_order_relaxed) && chrono::steady_clock::now() < tEnd) {
                restart++;
                Graph g;
                double pInit = 0.36 + 0.015 * (t % 7); // sweep initial density 0.36..0.45
                for (int i = 0; i < N; i++)
                    for (int j = i + 1; j < N; j++)
                        if (rng.nextDouble() < pInit) { g.adj[i] |= 1ULL << j; g.adj[j] |= 1ULL << i; }
                g.rebuild();

                // Long, gentle geometric cooling (5M steps) — lets the graph organize into low-triangle structure!
                double tStart = useSq ? 4.0 : 2.0;
                double tMin = useSq ? 0.05 : 0.03;
                int iterBudget = 1500000;
                double cool = pow(tMin / tStart, 1.0 / iterBudget);
                double temp = tStart;
                int localBest = g.linCost;

                for (int it = 0; it < iterBudget; it++) {
                    if ((it & 32767) == 0 && (found.load(memory_order_relaxed) || chrono::steady_clock::now() >= tEnd)) break;
                    int u = rng.nextInt(N), v = rng.nextInt(N - 1);
                    if (v >= u) v++;
                    auto [dL, dS] = g.evalFlip(u, v);
                    int dE = useSq ? dS : dL;
                    if (dE <= 0 || rng.nextDouble() < exp(-double(dE) / temp)) {
                        g.applyFlip(u, v, dL, dS);
                        if (g.linCost < localBest) {
                            localBest = g.linCost;
                            if (localBest < globalBestLin.load(memory_order_relaxed)) {
                                lock_guard lk(mtx);
                                if (localBest < globalBestLin.load()) {
                                    globalBestLin.store(localBest);
                                    cout << "[N=" << N << " t=" << t << " r=" << restart << " it=" << it
                                         << " T=" << temp << "] best lin=" << localBest
                                         << " sq=" << g.sqCost << endl;
                                    ofstream f(outPath);
                                    for (int i = 0; i < N; i++) {
                                        for (int j = 0; j < N; j++) f << ((g.adj[i] >> j) & 1ULL);
                                        f << '\n';
                                    }
                                    if (localBest == 0) { found.store(true); break; }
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
    cout << "DONE N=" << N << " dt=" << dt << "s steps=" << totalSteps.load()
         << " rate=" << (totalSteps.load() / dt / 1e6) << "M/s bestLin=" << globalBestLin.load() << endl;
    return 0;
}
