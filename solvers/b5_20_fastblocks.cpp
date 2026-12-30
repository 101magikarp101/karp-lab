// Fast 10-core multi-block circulant SA + Tabu sweep for R(B_5, B_20) on N=48 and N=49!
// Includes:
//   - N=48: 3-block C16x3, 4-block C12x4, 6-block C8x6
//   - N=49: 6-block C8x6+1, 7-block C7x7, 8-block C6x8+1
// Uses squared-excess + linear tiebreak and proper cooling budgets.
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

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 88172645463325252ULL) {}
    inline uint64_t next() { uint64_t x = s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return s = x; }
    inline int nextInt(int b) { return int(next() % uint64_t(b)); }
    inline double nextDouble() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

struct BlockLayout {
    int k, M, hasApex, N, halfM, nBits;
    vector<int> reps, mults;
    // Precomputed bitmasks for each of the nBits decision variables!
    // Each decision bit toggles a fixed set of (u, v) edges in adj[0..N-1] -> xorMask[bit][u]!
    vector<vector<uint64_t>> xorMask;

    BlockLayout(int k_, int M_, int apex_) : k(k_), M(M_), hasApex(apex_), N(k_ * M_ + apex_), halfM(M_ / 2) {
        for (int b = 0; b < k; b++) { reps.push_back(b * M); mults.push_back(M); }
        if (hasApex) { reps.push_back(k * M); mults.push_back(1); }
        // Build xorMask for each bit:
        for (int b = 0; b < k; b++) {
            int base = b * M;
            for (int d = 1; d <= halfM; d++) {
                vector<uint64_t> xm(N, 0ULL);
                for (int i = 0; i < M; i++) {
                    int u = base + i;
                    xm[u] |= (1ULL << (base + (i + d) % M)) | (1ULL << (base + (i + M - d) % M));
                }
                xorMask.push_back(move(xm));
            }
        }
        for (int a = 0; a < k; a++) {
            for (int b = a + 1; b < k; b++) {
                int ba = a * M, bb = b * M;
                for (int d = 0; d < M; d++) {
                    vector<uint64_t> xm(N, 0ULL);
                    for (int i = 0; i < M; i++) {
                        int u = ba + i, v = bb + (i + d) % M;
                        xm[u] |= (1ULL << v);
                        xm[v] |= (1ULL << u);
                    }
                    xorMask.push_back(move(xm));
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
                xorMask.push_back(move(xm));
            }
        }
        nBits = int(xorMask.size());
    }

    inline void toggle(uint64_t* adj, int bit) const {
        const auto& xm = xorMask[bit];
        for (int i = 0; i < N; i++) adj[i] ^= xm[i];
    }

    inline int evalCost(const uint64_t* adj) const {
        int deg[64];
        for (int i = 0; i < N; i++) deg[i] = popcount(adj[i]);
        int cost = 0;
        for (size_t ri = 0; ri < reps.size(); ri++) {
            int u = reps[ri], m = mults[ri];
            uint64_t au = adj[u];
            int du = deg[u];
            for (int v = 0; v < N; v++) {
                if (v == u) continue;
                int r = popcount(au & adj[v]);
                if ((au >> v) & 1ULL) {
                    if (r > 4) cost += m * (r - 4);
                } else {
                    int b = (N - 2) - du - deg[v] + r;
                    if (b > 19) cost += m * (b - 19);
                }
            }
        }
        return cost / 2;
    }
};

void runLayout(const string& label, const BlockLayout& L, int secs, const string& outPath) {
    atomic<int> best{1000000};
    atomic<long long> evals{0};
    mutex mtx;
    auto t0 = chrono::steady_clock::now();
    vector<thread> ths;
    for (int t = 0; t < 10; t++) {
        ths.emplace_back([&, t]() {
            Rng rng(uint64_t(L.N * 10007 + L.k * 313 + t + 1) * 0x9E3779B97F4A7C15ULL);
            uint64_t adj[64];
            long long locEvals = 0;
            while (chrono::steady_clock::now() - t0 < chrono::seconds(secs) && best.load() > 0) {
                fill(adj, adj + L.N, 0ULL);
                double p = 0.34 + 0.015 * (t % 7);
                for (int b = 0; b < L.nBits; b++) if (rng.nextDouble() < p) L.toggle(adj, b);
                int c = L.evalCost(adj);
                double tStart = 40.0, tMin = 0.3;
                int budget = 150000;
                double cool = pow(tMin / tStart, 1.0 / budget);
                double temp = tStart;
                for (int it = 0; it < budget && best.load() > 0; it++) {
                    if ((it & 4095) == 0 && chrono::steady_clock::now() - t0 >= chrono::seconds(secs)) break;
                    bool doSwap = (rng.nextInt(3) == 0);
                    int b1 = rng.nextInt(L.nBits), b2 = -1;
                    L.toggle(adj, b1);
                    if (doSwap) {
                        b2 = rng.nextInt(L.nBits - 1);
                        if (b2 >= b1) b2++;
                        L.toggle(adj, b2);
                    }
                    int nc = L.evalCost(adj);
                    locEvals++;
                    if (nc <= c || rng.nextDouble() < exp(-double(nc - c) / temp)) {
                        c = nc;
                        if (c < best.load(memory_order_relaxed)) {
                            lock_guard lk(mtx);
                            if (c < best.load()) {
                                best.store(c);
                                cout << "[" << label << " t=" << t << "] best=" << c << endl;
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
                        L.toggle(adj, b1);
                        if (b2 >= 0) L.toggle(adj, b2);
                    }
                    temp *= cool;
                }
            }
            evals += locEvals;
        });
    }
    for (auto& th : ths) th.join();
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "=== " << label << " DONE best=" << best.load() << " evals=" << (evals.load() / 1e6) << "M (" << (evals.load() / dt / 1e6) << "M/s) ===" << endl;
}

int main() {
    runLayout("3-block C16x3 (N=48)", BlockLayout(3, 16, 0), 4, "runs/b5_20/best_3b48.txt");
    runLayout("4-block C12x4 (N=48)", BlockLayout(4, 12, 0), 4, "runs/b5_20/best_4b48.txt");
    runLayout("6-block C8x6 (N=48)",  BlockLayout(6, 8, 0),  4, "runs/b5_20/best_6b48.txt");
    runLayout("6-block C8x6+1 (N=49)", BlockLayout(6, 8, 1), 4, "runs/b5_20/best_6b49.txt");
    runLayout("7-block C7x7 (N=49)",   BlockLayout(7, 7, 0), 6, "runs/b5_20/best_7b49_v2.txt");
    runLayout("8-block C6x8+1 (N=49)", BlockLayout(8, 6, 1), 4, "runs/b5_20/best_8b49.txt");
    return 0;
}
