// Fast multi-architecture block-circulant Tabu/SA for R(B_5, B_20) on N=48 and N=49:
//   - N=48: 2-block C_24+C_24 (48 bits)
//   - N=49: 7-block C_7 x 7 (168 bits)
//   - N=49: 3-block C_16 x 3 + apex (75 bits)
//   - N=49: 4-block C_12 x 4 + apex (124 bits)
// Uses 1-bit flips AND 2-bit swaps (critical for degree-preserving transitions!)
// Saves best N=49 matrix to runs/b5_20/best_block49.txt for GPU/CPU symmetry-breaking repair.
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

int evalOrbitCost(int N, const uint64_t* adj, const vector<int>& reps, const vector<int>& mults) {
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

// Generic k-block circulant of block size M (+ optional apex if hasApex): N = k*M + hasApex
struct BlockLayout {
    int k, M, hasApex, N;
    int halfM; // floor(M/2): diffs 1..halfM inside each block
    int nBits;
    vector<int> reps, mults;

    BlockLayout(int k_, int M_, int apex_) : k(k_), M(M_), hasApex(apex_), N(k_ * M_ + apex_), halfM(M_ / 2) {
        nBits = k * halfM + (k * (k - 1) / 2) * M + (hasApex ? k : 0);
        for (int b = 0; b < k; b++) { reps.push_back(b * M); mults.push_back(M); }
        if (hasApex) { reps.push_back(k * M); mults.push_back(1); }
    }

    void build(uint64_t* adj, const vector<uint8_t>& bits) const {
        fill(adj, adj + N, 0ULL);
        int pos = 0;
        // Diagonal blocks
        for (int b = 0; b < k; b++) {
            int base = b * M;
            for (int d = 1; d <= halfM; d++, pos++) {
                if (!bits[pos]) continue;
                for (int i = 0; i < M; i++) {
                    int u = base + i;
                    int v1 = base + (i + d) % M;
                    int v2 = base + (i + M - d) % M;
                    adj[u] |= (1ULL << v1) | (1ULL << v2);
                }
            }
        }
        // Cross blocks
        for (int a = 0; a < k; a++) {
            for (int b = a + 1; b < k; b++) {
                int ba = a * M, bb = b * M;
                for (int d = 0; d < M; d++, pos++) {
                    if (!bits[pos]) continue;
                    for (int i = 0; i < M; i++) {
                        int u = ba + i, v = bb + (i + d) % M;
                        adj[u] |= (1ULL << v);
                        adj[v] |= (1ULL << u);
                    }
                }
            }
        }
        // Apex
        if (hasApex) {
            int ap = k * M;
            for (int b = 0; b < k; b++, pos++) {
                if (!bits[pos]) continue;
                int base = b * M;
                for (int i = 0; i < M; i++) {
                    adj[ap] |= (1ULL << (base + i));
                    adj[base + i] |= (1ULL << ap);
                }
            }
        }
    }
};

void runLayout(const string& label, const BlockLayout& L, int secs, const string& outPath) {
    atomic<int> best{1000000};
    mutex mtx;
    auto t0 = chrono::steady_clock::now();
    vector<thread> ths;
    for (int t = 0; t < 10; t++) {
        ths.emplace_back([&, t]() {
            Rng rng(uint64_t(L.N * 1000 + L.k * 100 + t + 1) * 0x9E3779B97F4A7C15ULL);
            uint64_t adj[64];
            vector<uint8_t> bits(L.nBits);
            while (chrono::steady_clock::now() - t0 < chrono::seconds(secs) && best.load() > 0) {
                for (int i = 0; i < L.nBits; i++) bits[i] = (rng.nextDouble() < 0.38) ? 1 : 0;
                L.build(adj, bits);
                int c = evalOrbitCost(L.N, adj, L.reps, L.mults);
                double tStart = 60.0, tMin = 0.5;
                int budget = 60000;
                double cool = pow(tMin / tStart, 1.0 / budget);
                double temp = tStart;
                for (int it = 0; it < budget && best.load() > 0; it++) {
                    if ((it & 4095) == 0 && chrono::steady_clock::now() - t0 >= chrono::seconds(secs)) break;
                    bool doSwap = (rng.nextInt(3) == 0);
                    int b1 = rng.nextInt(L.nBits), b2 = -1;
                    bits[b1] ^= 1;
                    if (doSwap) {
                        b2 = rng.nextInt(L.nBits - 1);
                        if (b2 >= b1) b2++;
                        bits[b2] ^= 1;
                    }
                    L.build(adj, bits);
                    int nc = evalOrbitCost(L.N, adj, L.reps, L.mults);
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
                        bits[b1] ^= 1;
                        if (b2 >= 0) bits[b2] ^= 1;
                    }
                    temp *= cool;
                }
            }
        });
    }
    for (auto& th : ths) th.join();
    cout << "=== " << label << " DONE best=" << best.load() << " ===" << endl;
}

int main() {
    runLayout("2-block C24x2 (N=48)", BlockLayout(2, 24, 0), 4, "runs/b5_20/best_2b48.txt");
    runLayout("3-block C16x3+1 (N=49)", BlockLayout(3, 16, 1), 4, "runs/b5_20/best_3b49.txt");
    runLayout("4-block C12x4+1 (N=49)", BlockLayout(4, 12, 1), 4, "runs/b5_20/best_4b49.txt");
    runLayout("7-block C7x7 (N=49)", BlockLayout(7, 7, 0), 6, "runs/b5_20/best_7b49.txt");
    return 0;
}
