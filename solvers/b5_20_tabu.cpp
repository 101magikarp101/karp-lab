// Exoo-style Guided Conflict Tabu Search for Book Ramsey R(B_5, B_20) on N vertices!
// Instead of uniform random flips (which stall at cost ~250 on N=48 and ~355 on N=49),
// we maintain exact violating pairs and evaluate ALL direct conflict-resolving moves
// (flipping the violating pair OR flipping an edge to a common red/blue neighbour),
// choosing the best non-tabu move (with aspiration criterion).
// Also supports seeding from an existing matrix (--init) and saving best (--out).
#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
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
constexpr uint64_t ALL_N = (N == 64) ? ~0ULL : ((1ULL << N) - 1);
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
    int nThreads = 10, seconds = 15;
    string initPath = "", outPath = "runs/b5_20/best_tabu.txt";
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--threads" && i + 1 < argc) nThreads = stoi(argv[++i]);
        else if (a == "--seconds" && i + 1 < argc) seconds = stoi(argv[++i]);
        else if (a == "--init" && i + 1 < argc) initPath = argv[++i];
        else if (a == "--out" && i + 1 < argc) outPath = argv[++i];
    }

    Graph seedG;
    bool hasSeed = false;
    if (!initPath.empty()) {
        ifstream f(initPath);
        string line;
        int r = 0;
        while (r < N && getline(f, line)) {
            int c = 0;
            for (char ch : line) if (ch == '0' || ch == '1') {
                if (ch == '1') seedG.adj[r] |= 1ULL << c;
                c++;
            }
            if (c == N) r++;
        }
        if (r == N) { seedG.rebuild(); hasSeed = true; cout << "Loaded seed " << initPath << " cost=" << seedG.linCost << endl; }
    }

    atomic<int> globalBest{1000000};
    atomic<bool> found{false};
    atomic<long long> totalIters{0};
    mutex mtx;
    auto t0 = chrono::steady_clock::now();
    auto tEnd = t0 + chrono::seconds(seconds);

    vector<thread> ths;
    for (int t = 0; t < nThreads; t++) {
        ths.emplace_back([&, t]() {
            Rng rng(0xD1B54A32D192ED03ULL ^ (uint64_t(t + 1) * 0x94D049BB133111EBULL) ^ (uint64_t(N) << 32));
            int tabu[N][N]{};
            long long iters = 0;
            int restart = 0;
            vector<pair<int, int>> badPairs;
            badPairs.reserve(N * N / 2);

            while (!found.load(memory_order_relaxed) && chrono::steady_clock::now() < tEnd) {
                restart++;
                Graph g;
                if (hasSeed && (restart % 3 != 0)) {
                    g = seedG;
                    // Perturb 10-40 random edges to diversify
                    int kicks = (restart == 1 && t == 0) ? 0 : (10 + rng.nextInt(35));
                    for (int k = 0; k < kicks; k++) {
                        int u = rng.nextInt(N), v = rng.nextInt(N - 1); if (v >= u) v++;
                        auto [dL, dS] = g.evalFlip(u, v);
                        g.applyFlip(u, v, dL, dS);
                    }
                } else {
                    double p = 0.35 + 0.02 * (t % 6);
                    for (int i = 0; i < N; i++)
                        for (int j = i + 1; j < N; j++)
                            if (rng.nextDouble() < p) { g.adj[i] |= 1ULL << j; g.adj[j] |= 1ULL << i; }
                    g.rebuild();
                }

                for (int i = 0; i < N; i++) fill(tabu[i], tabu[i] + N, 0);
                int localBest = g.linCost;
                int noImp = 0;
                int maxNoImp = 25000;
                int baseTenure = 8 + (t % 5) * 4;

                for (int step = 1; step <= 200000 && noImp < maxNoImp; step++) {
                    if ((step & 2047) == 0 && (found.load(memory_order_relaxed) || chrono::steady_clock::now() >= tEnd)) break;
                    // Collect violating pairs
                    badPairs.clear();
                    for (int i = 0; i < N; i++) {
                        uint64_t ai = g.adj[i];
                        int di = g.deg[i];
                        for (int j = i + 1; j < N; j++) {
                            int r = g.cn[i][j];
                            if ((ai >> j) & 1ULL) {
                                if (r > MAX_R) badPairs.push_back({i, j});
                            } else {
                                if ((N - 2) - di - g.deg[j] + r > MAX_B) badPairs.push_back({i, j});
                            }
                        }
                    }
                    if (badPairs.empty()) {
                        // Verified 0!
                        g.rebuild();
                        if (g.linCost == 0) {
                            lock_guard lk(mtx);
                            globalBest.store(0);
                            ofstream f(outPath);
                            for (int i = 0; i < N; i++) {
                                for (int j = 0; j < N; j++) f << ((g.adj[i] >> j) & 1ULL);
                                f << '\n';
                            }
                            cout << "!!! TABU FOUND 0-COST WITNESS FOR N=" << N << " (t=" << t << " r=" << restart << " step=" << step << ") !!!" << endl;
                            found.store(true);
                            break;
                        }
                    }

                    // Pick 1 random violating pair (or 2 and take best move across their neighbourhoods!)
                    int bestU = -1, bestV = -1, bestDL = 1000000, bestDS = 1000000;
                    int bestScore = 1000000;
                    int bestTie = 0;
                    int nSamples = min<int>(badPairs.size(), 2);
                    for (int sp = 0; sp < nSamples; sp++) {
                        auto [x, y] = badPairs[rng.nextInt(int(badPairs.size()))];
                        bool isRed = (g.adj[x] >> y) & 1ULL;

                        auto consider = [&](int u, int v) {
                            if (u > v) swap(u, v);
                            auto [dL, dS] = g.evalFlip(u, v);
                            int newLin = g.linCost + dL;
                            bool isTabu = (tabu[u][v] > step);
                            if (isTabu && newLin >= localBest) return; // aspiration!
                            int sc = dL * 4 + dS; // blend linear + squared!
                            if (sc < bestScore) {
                                bestScore = sc; bestU = u; bestV = v; bestDL = dL; bestDS = dS; bestTie = 1;
                            } else if (sc == bestScore) {
                                bestTie++;
                                if (rng.nextInt(bestTie) == 0) { bestU = u; bestV = v; bestDL = dL; bestDS = dS; }
                            }
                        };

                        consider(x, y);
                        uint64_t common = isRed
                            ? (g.adj[x] & g.adj[y])
                            : (ALL_N & ~g.adj[x] & ~g.adj[y] & ~(1ULL << x) & ~(1ULL << y));
                        for (uint64_t m = common; m; m &= m - 1) {
                            int z = countr_zero(m);
                            consider(x, z);
                            consider(y, z);
                        }
                    }

                    if (bestU < 0) {
                        int u = rng.nextInt(N), v = rng.nextInt(N - 1); if (v >= u) v++;
                        if (u > v) swap(u, v);
                        auto [dL, dS] = g.evalFlip(u, v);
                        bestU = u; bestV = v; bestDL = dL; bestDS = dS;
                    }

                    g.applyFlip(bestU, bestV, bestDL, bestDS);
                    tabu[bestU][bestV] = step + baseTenure + rng.nextInt(12);
                    iters++;

                    if (g.linCost < localBest) {
                        localBest = g.linCost;
                        noImp = 0;
                        if (localBest < globalBest.load(memory_order_relaxed)) {
                            lock_guard lk(mtx);
                            if (localBest < globalBest.load()) {
                                globalBest.store(localBest);
                                cout << "[TABU N=" << N << " t=" << t << " r=" << restart << " step=" << step
                                     << "] best lin=" << localBest << " sq=" << g.sqCost << endl;
                                ofstream f(outPath);
                                for (int i = 0; i < N; i++) {
                                    for (int j = 0; j < N; j++) f << ((g.adj[i] >> j) & 1ULL);
                                    f << '\n';
                                }
                                if (localBest == 0) { found.store(true); break; }
                            }
                        }
                    } else {
                        noImp++;
                    }
                }
            }
            totalIters += iters;
        });
    }
    for (auto& th : ths) th.join();
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "TABU DONE N=" << N << " dt=" << dt << "s iters=" << totalIters.load()
         << " globalBest=" << globalBest.load() << endl;
    return 0;
}
