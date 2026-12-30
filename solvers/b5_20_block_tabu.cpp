// Steepest-descent Block-Tabu Search for Book Ramsey R(B_5, B_20) on N=46, 48, 49!
// Evaluates ALL nBits single-bit flips every step (steepest descent + dynamic tabu tenure),
// supporting both circulant (C_M) and dihedral/anti-circulant (D_M, Hankel cross-blocks) actions!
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

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 88172645463325252ULL) {}
    inline uint64_t next() { uint64_t x = s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return s = x; }
    inline int nextInt(int b) { return int(next() % uint64_t(b)); }
    inline double nextDouble() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

struct BlockLayout {
    int k, M, hasApex, N, halfM, nBits;
    bool dihedral; // if true, cross-blocks use anti-circulant (i + j = d mod M)
    vector<int> reps, mults;
    vector<vector<uint64_t>> xorMask;

    BlockLayout(int k_, int M_, int apex_, bool dih = false)
        : k(k_), M(M_), hasApex(apex_), N(k_ * M_ + apex_), halfM(M_ / 2), dihedral(dih) {
        for (int b = 0; b < k; b++) { reps.push_back(b * M); mults.push_back(M); }
        if (hasApex) { reps.push_back(k * M); mults.push_back(1); }
        for (int b = 0; b < k; b++) {
            int base = b * M;
            for (int d = 1; d <= halfM; d++) {
                vector<uint64_t> xm(N, 0ULL);
                for (int i = 0; i < M; i++) {
                    int u = base + i;
                    xm[u] |= (1ULL << (base + (i + d) % M)) | (1ULL << (base + (i + M - d) % M));
                }
                xorMask.push_back(std::move(xm));
            }
        }
        for (int a = 0; a < k; a++) {
            for (int b = a + 1; b < k; b++) {
                int ba = a * M, bb = b * M;
                for (int d = 0; d < M; d++) {
                    vector<uint64_t> xm(N, 0ULL);
                    for (int i = 0; i < M; i++) {
                        int j = dihedral ? ((d - i + M) % M) : ((i + d) % M);
                        int u = ba + i, v = bb + j;
                        xm[u] |= (1ULL << v);
                        xm[v] |= (1ULL << u);
                    }
                    xorMask.push_back(std::move(xm));
                }
            }
        }
        if (hasApex) {
            int ap = k * M;
            for (int b = 0; b < k; b++) {
                int base = b * M;
                vector<uint64_t> xm(N, 0ULL);
                for (int i = 0; i < M; i++) {
                    xm[ap] |= (1ULL << (base + i));
                    xm[base + i] |= (1ULL << ap);
                }
                xorMask.push_back(std::move(xm));
            }
        }
        nBits = int(xorMask.size());
    }

    inline void toggle(uint64_t* adj, int bit) const {
        const auto& xm = xorMask[bit];
        for (int i = 0; i < N; i++) adj[i] ^= xm[i];
    }

    // Returns (linCost, sqCost) using orbit representatives (for dihedral, check ALL vertices? Wait:
    // in dihedral, rotation i -> i+1 sends (i, d-i) -> (i+1, d-i-1) which is STILL sum d!
    // So C_M acts by i -> i+1 on A and j -> j-1 on B, preserving EVERY block orbit!
    // Hence reps {b*M} with mults {M} is 100% exact for dihedral too!)
    inline pair<int, int> evalCost(const uint64_t* adj) const {
        int deg[64];
        for (int i = 0; i < N; i++) deg[i] = popcount(adj[i]);
        int lin = 0, sq = 0;
        for (size_t ri = 0; ri < reps.size(); ri++) {
            int u = reps[ri], m = mults[ri];
            uint64_t au = adj[u];
            int du = deg[u];
            for (int v = 0; v < N; v++) {
                if (v == u) continue;
                int r = popcount(au & adj[v]);
                int e = 0;
                if ((au >> v) & 1ULL) {
                    if (r > 4) e = r - 4;
                } else {
                    int b = (N - 2) - du - deg[v] + r;
                    if (b > 19) e = b - 19;
                }
                if (e) { lin += m * e; sq += m * e * e; }
            }
        }
        return {lin / 2, sq / 2};
    }
};

void runTabu(const string& label, const BlockLayout& L, int secs, const string& outPath) {
    atomic<int> best{1000000};
    atomic<long long> steps{0};
    mutex mtx;
    auto t0 = chrono::steady_clock::now();
    vector<thread> ths;
    for (int t = 0; t < 10; t++) {
        ths.emplace_back([&, t]() {
            Rng rng(uint64_t(L.N * 10007 + L.k * 313 + (L.dihedral ? 77 : 0) + t + 1) * 0x9E3779B97F4A7C15ULL);
            uint64_t adj[64];
            vector<int> tabu(L.nBits, 0);
            long long locSteps = 0;
            while (chrono::steady_clock::now() - t0 < chrono::seconds(secs) && best.load() > 0) {
                fill(adj, adj + L.N, 0ULL);
                double p = 0.34 + 0.02 * (t % 7);
                for (int b = 0; b < L.nBits; b++) if (rng.nextDouble() < p) L.toggle(adj, b);
                fill(tabu.begin(), tabu.end(), 0);
                auto [curL, curS] = L.evalCost(adj);
                int locBest = curL;
                int noImp = 0;
                int maxNoImp = 600;
                int baseTen = max(4, L.nBits / 6) + (t % 5) * 2;

                for (int step = 1; step <= 8000 && noImp < maxNoImp && best.load() > 0; step++) {
                    if ((step & 63) == 0 && chrono::steady_clock::now() - t0 >= chrono::seconds(secs)) break;
                    int bestB = -1, bestL = 100000000, bestS = 100000000, bestTie = 0;
                    for (int b = 0; b < L.nBits; b++) {
                        L.toggle(adj, b);
                        auto [nL, nS] = L.evalCost(adj);
                        L.toggle(adj, b);
                        bool isT = (tabu[b] > step);
                        if (isT && nL >= locBest) continue;
                        int sc = nL * 2 + nS;
                        int bsc = bestL * 2 + bestS;
                        if (sc < bsc) {
                            bestL = nL; bestS = nS; bestB = b; bestTie = 1;
                        } else if (sc == bsc) {
                            bestTie++;
                            if (rng.nextInt(bestTie) == 0) { bestL = nL; bestS = nS; bestB = b; }
                        }
                    }
                    if (bestB < 0) bestB = rng.nextInt(L.nBits);
                    L.toggle(adj, bestB);
                    curL = bestL; curS = bestS;
                    tabu[bestB] = step + baseTen + rng.nextInt(6);
                    locSteps++;

                    if (curL < locBest) {
                        locBest = curL;
                        noImp = 0;
                        if (locBest < best.load(memory_order_relaxed)) {
                            lock_guard lk(mtx);
                            if (locBest < best.load()) {
                                best.store(locBest);
                                cout << "[" << label << " t=" << t << "] best=" << locBest << endl;
                                if (!outPath.empty()) {
                                    ofstream f(outPath);
                                    for (int i = 0; i < L.N; i++) {
                                        for (int j = 0; j < L.N; j++) f << ((adj[i] >> j) & 1ULL);
                                        f << '\n';
                                    }
                                }
                            }
                        }
                    } else {
                        noImp++;
                    }
                }
            }
            steps += locSteps;
        });
    }
    for (auto& th : ths) th.join();
    cout << "=== " << label << " DONE best=" << best.load() << " steps=" << steps.load() << " ===" << endl;
}

int main() {
    runTabu("2-block C23x2 (N=46)",   BlockLayout(2, 23, 0, false), 3, "runs/b5_20/tabu_2b46.txt");
    runTabu("2-block D23 (N=46)",     BlockLayout(2, 23, 0, true),  3, "runs/b5_20/tabu_d23_46.txt");
    runTabu("2-block C24x2 (N=48)",   BlockLayout(2, 24, 0, false), 4, "runs/b5_20/tabu_2b48.txt");
    runTabu("2-block D24 (N=48)",     BlockLayout(2, 24, 0, true),  4, "runs/b5_20/tabu_d24_48.txt");
    runTabu("3-block C16x3 (N=48)",   BlockLayout(3, 16, 0, false), 4, "runs/b5_20/tabu_3b48.txt");
    runTabu("3-block C16x3+1 (N=49)", BlockLayout(3, 16, 1, false), 4, "runs/b5_20/tabu_3b49.txt");
    runTabu("7-block C7x7 (N=49)",    BlockLayout(7, 7, 0, false),  5, "runs/b5_20/tabu_7b49.txt");
    return 0;
}
