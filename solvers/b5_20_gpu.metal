// SIMDgroup-cooperative Metal GPU Simulated Annealing for Book Ramsey R(B_5, B_20) on N <= 64 vertices.
// Each threadgroup = 1 SIMDgroup (32 threads) owning ONE graph in ultra-fast threadgroup SRAM:
//   - threadgroup ulong adj[64]  (512 bytes)
//   - threadgroup uchar deg[64]  (64 bytes)
// For every candidate edge flip (u, v), all 32 lanes evaluate w = lane and w = lane + 32 in parallel
// using hardware popcount + simd_sum()!
// Supports BOTH linear excess and squared excess energy (mode=0 linear, mode=1 squared).
#include <metal_stdlib>
using namespace metal;

constant uint MAX_R = 4;
constant uint MAX_B = 19;

struct Params {
    uint N;
    uint steps;
    uint mode;       // 0 = linear excess, 1 = squared excess
    uint nChains;
    float tStart;
    float tMin;
    uint seedBase;
    uint useInit;    // 1 = load initial graphs from adjBuf
};

inline uint xorshift32(thread uint& s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

inline int exc(int val, int cap) {
    return val > cap ? (val - cap) : 0;
}

inline int costTerm(int e, uint mode) {
    return mode ? (e * e) : e;
}

kernel void sa_book_ramsey(device ulong* adjBuf [[buffer(0)]],
                           device int* bestCostBuf [[buffer(1)]],
                           device ulong* bestAdjBuf [[buffer(2)]],
                           constant Params& P [[buffer(3)]],
                           uint tgId [[threadgroup_position_in_grid]],
                           uint lane [[thread_index_in_simdgroup]]) {
    if (tgId >= P.nChains) return;
    uint N = P.N;
    int nm2 = int(N) - 2;

    threadgroup ulong adj[64];
    threadgroup int deg[64];

    // Load or initialize graph in threadgroup memory
    uint rng = (P.seedBase ^ (tgId * 2654435761u + 1013904223u)) | 1u;
    if (P.useInit) {
        for (uint i = lane; i < N; i += 32u) {
            ulong row = adjBuf[size_t(tgId) * 64 + i];
            adj[i] = row;
            deg[i] = int(popcount(row));
        }
    } else {
        if (lane == 0) {
            for (uint i = 0; i < N; i++) adj[i] = 0ul;
            // Vary initial density across chains: 0.34 .. 0.46
            float pInit = 0.34f + 0.12f * float(tgId & 15u) / 15.0f;
            uint thresh = uint(pInit * 4294967295.0f);
            for (uint i = 0; i < N; i++) {
                for (uint j = i + 1; j < N; j++) {
                    if (xorshift32(rng) < thresh) {
                        adj[i] |= (1ul << j);
                        adj[j] |= (1ul << i);
                    }
                }
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for (uint i = lane; i < N; i += 32u) {
            deg[i] = int(popcount(adj[i]));
        }
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    // Compute initial exact linear and mode cost cooperatively
    int localLin = 0, localE = 0;
    for (uint i = lane; i < N; i += 32u) {
        ulong ai = adj[i];
        int di = deg[i];
        for (uint j = i + 1; j < N; j++) {
            int r = int(popcount(ai & adj[j]));
            int e = ((ai >> j) & 1ul) ? exc(r, int(MAX_R)) : exc(nm2 - di - deg[j] + r, int(MAX_B));
            localLin += e;
            localE += costTerm(e, P.mode);
        }
    }
    int curLin = simd_sum(localLin);
    int curE = simd_sum(localE);
    int bestLin = curLin;

    // Save initial best
    if (lane == 0) bestCostBuf[tgId] = bestLin;
    for (uint i = lane; i < N; i += 32u) bestAdjBuf[size_t(tgId) * 64 + i] = adj[i];

    // Annealing schedule
    float temp = P.tStart;
    float cool = pow(P.tMin / P.tStart, 1.0f / float(P.steps));

    for (uint step = 0; step < P.steps; step++) {
        // Lane 0 picks candidate edge (u, v) and broadcasts to SIMDgroup
        uint uv = 0;
        if (lane == 0) {
            uint u = xorshift32(rng) % N;
            uint v = xorshift32(rng) % (N - 1u);
            if (v >= u) v++;
            uv = (u << 8) | v;
        }
        uv = simd_broadcast_first(uv);
        uint u = uv >> 8;
        uint v = uv & 255u;

        ulong au = adj[u];
        ulong av = adj[v];
        int du = deg[u];
        int dv = deg[v];
        bool wasEdge = ((au >> v) & 1ul) != 0;
        int s = wasEdge ? -1 : 1;

        int dLin = 0, dE = 0;

        // Lane 0 handles pair (u, v) itself
        if (lane == 0) {
            int ruv = int(popcount(au & av));
            int oE = wasEdge ? exc(ruv, int(MAX_R)) : exc(nm2 - du - dv + ruv, int(MAX_B));
            int nE = (!wasEdge) ? exc(ruv, int(MAX_R)) : exc(nm2 - (du + s) - (dv + s) + ruv, int(MAX_B));
            dLin += nE - oE;
            dE += costTerm(nE, P.mode) - costTerm(oE, P.mode);
        }

        // All 32 lanes handle w = lane and w = lane + 32
        for (uint w = lane; w < N; w += 32u) {
            if (w == u || w == v) continue;
            ulong aw = adj[w];
            int dw = deg[w];
            bool uw = ((au >> w) & 1ul) != 0;
            bool vw = ((av >> w) & 1ul) != 0;

            if (uw && vw) {
                int ruw = int(popcount(au & aw));
                int o1 = exc(ruw, int(MAX_R)), n1 = exc(ruw + s, int(MAX_R));
                dLin += n1 - o1; dE += costTerm(n1, P.mode) - costTerm(o1, P.mode);

                int rvw = int(popcount(av & aw));
                int o2 = exc(rvw, int(MAX_R)), n2 = exc(rvw + s, int(MAX_R));
                dLin += n2 - o2; dE += costTerm(n2, P.mode) - costTerm(o2, P.mode);
            } else if (!uw && !vw) {
                int ruw = int(popcount(au & aw));
                int ob1 = nm2 - du - dw + ruw;
                int o1 = exc(ob1, int(MAX_B)), n1 = exc(ob1 - s, int(MAX_B));
                dLin += n1 - o1; dE += costTerm(n1, P.mode) - costTerm(o1, P.mode);

                int rvw = int(popcount(av & aw));
                int ob2 = nm2 - dv - dw + rvw;
                int o2 = exc(ob2, int(MAX_B)), n2 = exc(ob2 - s, int(MAX_B));
                dLin += n2 - o2; dE += costTerm(n2, P.mode) - costTerm(o2, P.mode);
            }
            // Note: if uw != vw, neither (u,w) nor (v,w) changes cost!
        }

        int totDLin = simd_sum(dLin);
        int totDE = simd_sum(dE);

        uint accept = 0;
        if (lane == 0) {
            if (totDE <= 0) {
                accept = 1;
            } else {
                float u01 = float(xorshift32(rng)) * (1.0f / 4294967296.0f);
                if (u01 < exp(-float(totDE) / temp)) accept = 1;
            }
        }
        accept = simd_broadcast_first(accept);

        if (accept) {
            if (lane == 0) {
                adj[u] = au ^ (1ul << v);
                adj[v] = av ^ (1ul << u);
                deg[u] = du + s;
                deg[v] = dv + s;
            }
            curLin += totDLin;
            curE += totDE;
            if (curLin < bestLin) {
                bestLin = curLin;
                if (lane == 0) bestCostBuf[tgId] = bestLin;
                threadgroup_barrier(mem_flags::mem_threadgroup);
                for (uint i = lane; i < N; i += 32u) bestAdjBuf[size_t(tgId) * 64 + i] = adj[i];
                if (bestLin == 0) break;
            }
        }
        temp *= cool;
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }

    // Write final state back for multi-round continuation
    for (uint i = lane; i < N; i += 32u) adjBuf[size_t(tgId) * 64 + i] = adj[i];
}
