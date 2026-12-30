// Fast 10-core SA over:
//   Mode 1: 2-block circulant on 24 + 24 = 48 vertices (48 bits: mA[12], mB[12], mAB[24])
//   Mode 2: 7-block circulant on 7 x 7 = 49 vertices (C_7 symmetry: 7*3 + 21*7 = 168 bits)
//   Mode 3: 3-block circulant on 16 + 16 + 16 + 1 = 49 vertices (C_16 symmetry: 3*8 + 3*16 + 3 = 75 bits)
// Evaluates exact cost in microseconds!
#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <mutex>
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

// Fast exact cost for C_m-symmetric graph on N vertices (only check 1 representative per orbit!)
int evalOrbitCost(int N, const uint64_t* adj, const vector<int>& reps, const vector<int>& mults) {
    uint64_t allM = (1ULL << N) - 1;
    int deg[64];
    for (int i = 0; i < N; i++) deg[i] = popcount(adj[i]);
    int cost = 0;
    for (size_t ri = 0; ri < reps.size(); ri++) {
        int u = reps[ri];
        int m = mults[ri];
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

void build2Block48(uint64_t* adj, uint32_t mA, uint32_t mB, uint32_t mAB) {
    fill(adj, adj + 48, 0ULL);
    for (int i = 0; i < 24; i++) {
        for (int d = 1; d <= 12; d++) {
            if (mA & (1u << (d - 1))) {
                adj[i] |= (1ULL << ((i + d) % 24)) | (1ULL << ((i + 24 - d) % 24));
            }
            if (mB & (1u << (d - 1))) {
                adj[24 + i] |= (1ULL << (24 + (i + d) % 24)) | (1ULL << (24 + (i + 24 - d) % 24));
            }
        }
        for (int d = 0; d < 24; d++) {
            if (mAB & (1u << d)) {
                int b = 24 + (i + d) % 24;
                adj[i] |= (1ULL << b);
                adj[b] |= (1ULL << i);
            }
        }
    }
}

void build7Block49(uint64_t* adj, const uint8_t* diag, const uint8_t* cross) {
    // 7 blocks of size 7: diag[b] has 3 bits (diffs 1,2,3); cross[idx] (21 pairs a<b) has 7 bits.
    fill(adj, adj + 49, 0ULL);
    for (int b = 0; b < 7; b++) {
        uint8_t m = diag[b];
        for (int i = 0; i < 7; i++) {
            for (int d = 1; d <= 3; d++) {
                if (m & (1u << (d - 1))) {
                    adj[7 * b + i] |= (1ULL << (7 * b + (i + d) % 7)) | (1ULL << (7 * b + (i + 7 - d) % 7));
                }
            }
        }
    }
    int idx = 0;
    for (int a = 0; a < 7; a++) {
        for (int b = a + 1; b < 7; b++, idx++) {
            uint8_t m = cross[idx];
            for (int i = 0; i < 7; i++) {
                for (int d = 0; d < 7; d++) {
                    if (m & (1u << d)) {
                        int u = 7 * a + i, v = 7 * b + (i + d) % 7;
                        adj[u] |= (1ULL << v);
                        adj[v] |= (1ULL << u);
                    }
                }
            }
        }
    }
}

int main() {
    int nThreads = 10;
    // 1. Test 2-block circulant on N = 48 (4 seconds)
    {
        atomic<int> best{1000000};
        mutex mtx;
        auto t0 = chrono::steady_clock::now();
        vector<thread> ths;
        for (int t = 0; t < nThreads; t++) {
            ths.emplace_back([&, t]() {
                Rng rng(1001ULL + t * 999983ULL);
                vector<int> reps = {0, 24}, mults = {24, 24};
                uint64_t adj[48];
                while (chrono::steady_clock::now() - t0 < chrono::seconds(4) && best.load() > 0) {
                    uint32_t mA = rng.next() & 4095u, mB = rng.next() & 4095u, mAB = rng.next() & ((1u << 24) - 1);
                    // bias density ~0.4
                    mA &= (rng.next() & 4095u); mB &= (rng.next() & 4095u);
                    build2Block48(adj, mA, mB, mAB);
                    int c = evalOrbitCost(48, adj, reps, mults);
                    double temp = 120.0;
                    for (int it = 0; it < 20000 && best.load() > 0; it++) {
                        int bit = rng.nextInt(48);
                        uint32_t nA = mA, nB = mB, nAB = mAB;
                        if (bit < 12) nA ^= 1u << bit;
                        else if (bit < 24) nB ^= 1u << (bit - 12);
                        else nAB ^= 1u << (bit - 24);
                        build2Block48(adj, nA, nB, nAB);
                        int nc = evalOrbitCost(48, adj, reps, mults);
                        if (nc <= c || rng.nextDouble() < exp(-double(nc - c) / temp)) {
                            mA = nA; mB = nB; mAB = nAB; c = nc;
                            if (c < best.load(memory_order_relaxed)) {
                                lock_guard lk(mtx);
                                if (c < best.load()) {
                                    best.store(c);
                                    cout << "[2-block N=48] best=" << c << " mA=" << mA << " mB=" << mB << " mAB=" << mAB << endl;
                                }
                            }
                        }
                        temp *= 0.9996;
                    }
                }
            });
        }
        for (auto& th : ths) th.join();
        cout << "2-block N=48 DONE best=" << best.load() << endl;
    }

    // 2. Test 7-block circulant on N = 49 (6 seconds)
    {
        atomic<int> best{1000000};
        mutex mtx;
        auto t0 = chrono::steady_clock::now();
        vector<thread> ths;
        for (int t = 0; t < nThreads; t++) {
            ths.emplace_back([&, t]() {
                Rng rng(7007ULL + t * 999983ULL);
                vector<int> reps = {0, 7, 14, 21, 28, 35, 42}, mults = {7, 7, 7, 7, 7, 7, 7};
                uint64_t adj[49];
                while (chrono::steady_clock::now() - t0 < chrono::seconds(6) && best.load() > 0) {
                    uint8_t diag[7], cross[21];
                    for (int i = 0; i < 7; i++) diag[i] = uint8_t(rng.next() & 7u);
                    for (int i = 0; i < 21; i++) cross[i] = uint8_t(rng.next() & 127u);
                    build7Block49(adj, diag, cross);
                    int c = evalOrbitCost(49, adj, reps, mults);
                    double temp = 80.0;
                    for (int it = 0; it < 40000 && best.load() > 0; it++) {
                        int bit = rng.nextInt(168);
                        if (bit < 21) diag[bit / 3] ^= (1u << (bit % 3));
                        else cross[(bit - 21) / 7] ^= (1u << ((bit - 21) % 7));
                        build7Block49(adj, diag, cross);
                        int nc = evalOrbitCost(49, adj, reps, mults);
                        if (nc <= c || rng.nextDouble() < exp(-double(nc - c) / temp)) {
                            c = nc;
                            if (c < best.load(memory_order_relaxed)) {
                                lock_guard lk(mtx);
                                if (c < best.load()) {
                                    best.store(c);
                                    cout << "[7-block N=49] best=" << c << endl;
                                }
                            }
                        } else {
                            if (bit < 21) diag[bit / 3] ^= (1u << (bit % 3));
                            else cross[(bit - 21) / 7] ^= (1u << ((bit - 21) % 7));
                        }
                        temp *= 0.9998;
                    }
                }
            });
        }
        for (auto& th : ths) th.join();
        cout << "7-block N=49 DONE best=" << best.load() << endl;
    }
    return 0;
}
