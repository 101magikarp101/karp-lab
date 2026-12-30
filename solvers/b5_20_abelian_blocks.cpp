// General Abelian-Group Multi-Block Tabu Search for R(B_5, B_20) on N=48 and N=49!
// Tests non-cyclic groups of order 16 (Z_2^4, Z_4 x Z_4, Z_2 x Z_8) and order 12 (Z_2 x Z_6)
// acting on k blocks (+ optional apex)!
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

struct Group {
    string name;
    int M;
    vector<vector<int>> add;
    vector<int> neg;
};

Group makeAbelian(const string& name, const vector<int>& dims) {
    int M = 1;
    for (int d : dims) M *= d;
    Group g{name, M, vector<vector<int>>(M, vector<int>(M)), vector<int>(M)};
    auto dec = [&](int x) {
        vector<int> v(dims.size());
        for (int i = int(dims.size()) - 1; i >= 0; i--) { v[i] = x % dims[i]; x /= dims[i]; }
        return v;
    };
    auto enc = [&](const vector<int>& v) {
        int x = 0;
        for (size_t i = 0; i < dims.size(); i++) x = x * dims[i] + v[i];
        return x;
    };
    for (int a = 0; a < M; a++) {
        auto va = dec(a);
        vector<int> vn(dims.size());
        for (size_t i = 0; i < dims.size(); i++) vn[i] = (dims[i] - va[i]) % dims[i];
        g.neg[a] = enc(vn);
        for (int b = 0; b < M; b++) {
            auto vb = dec(b);
            vector<int> vs(dims.size());
            for (size_t i = 0; i < dims.size(); i++) vs[i] = (va[i] + vb[i]) % dims[i];
            g.add[a][b] = enc(vs);
        }
    }
    return g;
}

struct GroupBlockLayout {
    int k, M, hasApex, N, nBits;
    vector<int> reps, mults;
    vector<vector<uint64_t>> xorMask;

    GroupBlockLayout(const Group& G, int k_, int apex_) : k(k_), M(G.M), hasApex(apex_), N(k_ * G.M + apex_) {
        for (int b = 0; b < k; b++) { reps.push_back(b * M); mults.push_back(M); }
        if (hasApex) { reps.push_back(k * M); mults.push_back(1); }
        // Diagonal symmetric pairs {d, -d} for d != 0
        vector<pair<int, int>> symPairs;
        vector<bool> seen(M, false);
        seen[0] = true;
        for (int d = 1; d < M; d++) {
            if (seen[d]) continue;
            int nd = G.neg[d];
            seen[d] = seen[nd] = true;
            symPairs.push_back({d, nd});
        }
        for (int b = 0; b < k; b++) {
            int base = b * M;
            for (auto [d1, d2] : symPairs) {
                vector<uint64_t> xm(N, 0ULL);
                for (int i = 0; i < M; i++) {
                    int u = base + i;
                    xm[u] |= (1ULL << (base + G.add[i][d1])) | (1ULL << (base + G.add[i][d2]));
                }
                xorMask.push_back(std::move(xm));
            }
        }
        // Cross blocks
        for (int a = 0; a < k; a++) {
            for (int b = a + 1; b < k; b++) {
                int ba = a * M, bb = b * M;
                for (int d = 0; d < M; d++) {
                    vector<uint64_t> xm(N, 0ULL);
                    for (int i = 0; i < M; i++) {
                        int u = ba + i, v = bb + G.add[i][d];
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

void runTabu(const string& label, const GroupBlockLayout& L, int secs, const string& outPath) {
    atomic<int> best{1000000};
    mutex mtx;
    auto t0 = chrono::steady_clock::now();
    vector<thread> ths;
    for (int t = 0; t < 10; t++) {
        ths.emplace_back([&, t]() {
            Rng rng(uint64_t(L.N * 10007 + L.nBits * 313 + t + 1) * 0x9E3779B97F4A7C15ULL);
            uint64_t adj[64];
            vector<int> tabu(L.nBits, 0);
            while (chrono::steady_clock::now() - t0 < chrono::seconds(secs) && best.load() > 0) {
                fill(adj, adj + L.N, 0ULL);
                double p = 0.34 + 0.02 * (t % 7);
                for (int b = 0; b < L.nBits; b++) if (rng.nextDouble() < p) L.toggle(adj, b);
                fill(tabu.begin(), tabu.end(), 0);
                auto [curL, curS] = L.evalCost(adj);
                int locBest = curL, noImp = 0, baseTen = max(4, L.nBits / 6) + (t % 5) * 2;
                for (int step = 1; step <= 6000 && noImp < 500 && best.load() > 0; step++) {
                    if ((step & 63) == 0 && chrono::steady_clock::now() - t0 >= chrono::seconds(secs)) break;
                    int bestB = -1, bestL = 100000000, bestS = 100000000, bestTie = 0;
                    for (int b = 0; b < L.nBits; b++) {
                        L.toggle(adj, b);
                        auto [nL, nS] = L.evalCost(adj);
                        L.toggle(adj, b);
                        if (tabu[b] > step && nL >= locBest) continue;
                        int sc = nL * 2 + nS, bsc = bestL * 2 + bestS;
                        if (sc < bsc) { bestL = nL; bestS = nS; bestB = b; bestTie = 1; }
                        else if (sc == bsc && rng.nextInt(++bestTie) == 0) { bestL = nL; bestS = nS; bestB = b; }
                    }
                    if (bestB < 0) bestB = rng.nextInt(L.nBits);
                    L.toggle(adj, bestB);
                    curL = bestL; curS = bestS;
                    tabu[bestB] = step + baseTen + rng.nextInt(6);
                    if (curL < locBest) {
                        locBest = curL; noImp = 0;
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
                    } else noImp++;
                }
            }
        });
    }
    for (auto& th : ths) th.join();
    cout << "=== " << label << " DONE best=" << best.load() << " (nBits=" << L.nBits << ") ===" << endl;
}

int main() {
    auto Z2_4 = makeAbelian("Z2^4", {2, 2, 2, 2});
    auto Z4_2 = makeAbelian("Z4xZ4", {4, 4});
    auto Z2_8 = makeAbelian("Z2xZ8", {2, 8});
    auto Z2_6 = makeAbelian("Z2xZ6", {2, 6});
    runTabu("3x(Z2^4) N=48",   GroupBlockLayout(Z2_4, 3, 0), 4, "runs/b5_20/ab_z24_48.txt");
    runTabu("3x(Z4xZ4) N=48",  GroupBlockLayout(Z4_2, 3, 0), 4, "runs/b5_20/ab_z42_48.txt");
    runTabu("3x(Z2xZ8) N=48",  GroupBlockLayout(Z2_8, 3, 0), 4, "runs/b5_20/ab_z28_48.txt");
    runTabu("3x(Z2^4)+1 N=49", GroupBlockLayout(Z2_4, 3, 1), 4, "runs/b5_20/ab_z24_49.txt");
    runTabu("3x(Z4xZ4)+1 N=49",GroupBlockLayout(Z4_2, 3, 1), 4, "runs/b5_20/ab_z42_49.txt");
    runTabu("4x(Z2xZ6)+1 N=49",GroupBlockLayout(Z2_6, 4, 1), 4, "runs/b5_20/ab_z26_49.txt");
    return 0;
}
