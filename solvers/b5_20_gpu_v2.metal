// Upgraded SIMDgroup-cooperative Metal GPU SA v2 for Book Ramsey R(B_5, B_20) (N <= 64).
// Upgrades over v1:
//  1. Mixed moves: single-edge flip + degree-preserving hinge move + degree-preserving 2-switch!
//  2. Exact sequential flip-delta evaluation (zero drift) with active-mask skipping.
//  3. Barrier only when state mutates (higher flips/s when cold).
//  4. Per-chain temperature ladder across 32 temperature bands.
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
    uint useInit;
    uint moveMode;   // 0 = single only, 1 = 40% single + 35% hinge + 25% 2-switch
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

// Pick a uniformly-ish random set bit from a non-zero 64-bit mask (lane 0 only)
inline uint pickBit(ulong mask, uint r) {
    uint rot = r & 63u;
    ulong rotated = (mask >> rot) | (mask << (64u - rot));
    uint tz = uint(ctz(rotated));
    return (tz + rot) & 63u;
}

// Compute exact delta (dLin, dE) of flipping edge (u, v) in current (adj, deg).
// All 32 lanes participate; result is identical on all lanes via simd_sum.
inline void evalFlip(threadgroup const ulong* adj, threadgroup const int* deg,
                     uint u, uint v, uint N, uint mode, uint lane,
                     thread int& totDLin, thread int& totDE) {
    int nm2 = int(N) - 2;
    ulong au = adj[u];
    ulong av = adj[v];
    int du = deg[u];
    int dv = deg[v];
    bool wasEdge = ((au >> v) & 1ul) != 0;
    int s = wasEdge ? -1 : 1;

    int dLin = 0, dE = 0;
    if (lane == 0) {
        int ruv = int(popcount(au & av));
        int oE = wasEdge ? exc(ruv, int(MAX_R)) : exc(nm2 - du - dv + ruv, int(MAX_B));
        int nE = (!wasEdge) ? exc(ruv, int(MAX_R)) : exc(nm2 - (du + s) - (dv + s) + ruv, int(MAX_B));
        dLin += nE - oE;
        dE += costTerm(nE, mode) - costTerm(oE, mode);
    }

    ulong commonRed = au & av;
    ulong commonBlue = (~au) & (~av);
    ulong active = commonRed | commonBlue;

    for (uint w = lane; w < N; w += 32u) {
        if (w == u || w == v) continue;
        if (((active >> w) & 1ul) == 0) continue;
        ulong aw = adj[w];
        if ((commonRed >> w) & 1ul) {
            int ruw = int(popcount(au & aw));
            int o1 = exc(ruw, int(MAX_R)), n1 = exc(ruw + s, int(MAX_R));
            dLin += n1 - o1; dE += costTerm(n1, mode) - costTerm(o1, mode);

            int rvw = int(popcount(av & aw));
            int o2 = exc(rvw, int(MAX_R)), n2 = exc(rvw + s, int(MAX_R));
            dLin += n2 - o2; dE += costTerm(n2, mode) - costTerm(o2, mode);
        } else {
            int dw = deg[w];
            int ruw = int(popcount(au & aw));
            int ob1 = nm2 - du - dw + ruw;
            int o1 = exc(ob1, int(MAX_B)), n1 = exc(ob1 - s, int(MAX_B));
            dLin += n1 - o1; dE += costTerm(n1, mode) - costTerm(o1, mode);

            int rvw = int(popcount(av & aw));
            int ob2 = nm2 - dv - dw + rvw;
            int o2 = exc(ob2, int(MAX_B)), n2 = exc(ob2 - s, int(MAX_B));
            dLin += n2 - o2; dE += costTerm(n2, mode) - costTerm(o2, mode);
        }
    }
    totDLin = simd_sum(dLin);
    totDE = simd_sum(dE);
}

inline void applyFlip(threadgroup ulong* adj, threadgroup int* deg, uint u, uint v, uint lane) {
    if (lane == 0) {
        ulong au = adj[u];
        int s = (((au >> v) & 1ul) != 0) ? -1 : 1;
        adj[u] = au ^ (1ul << v);
        adj[v] ^= (1ul << u);
        deg[u] += s;
        deg[v] += s;
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
}

kernel void sa_book_ramsey_v2(device ulong* adjBuf [[buffer(0)]],
                              device int* bestCostBuf [[buffer(1)]],
                              device ulong* bestAdjBuf [[buffer(2)]],
                              constant Params& P [[buffer(3)]],
                              uint tgId [[threadgroup_position_in_grid]],
                              uint lane [[thread_index_in_simdgroup]]) {
    if (tgId >= P.nChains) return;
    uint N = P.N;
    int nm2 = int(N) - 2;
    ulong allMask = (N == 64u) ? ~0ul : ((1ul << N) - 1ul);

    threadgroup ulong adj[64];
    threadgroup int deg[64];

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
        simdgroup_barrier(mem_flags::mem_threadgroup);
        for (uint i = lane; i < N; i += 32u) deg[i] = int(popcount(adj[i]));
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);

    // Initial exact cost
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

    if (lane == 0) bestCostBuf[tgId] = bestLin;
    for (uint i = lane; i < N; i += 32u) bestAdjBuf[size_t(tgId) * 64 + i] = adj[i];

    // Per-chain temperature band (32 bands from 0.4x to 2.4x tStart)
    float band = float(tgId & 31u) / 31.0f;
    float t0 = P.tStart * (0.4f + 2.0f * band);
    float temp = t0;
    float cool = pow(P.tMin / t0, 1.0f / float(P.steps));

    for (uint step = 0; step < P.steps; step++) {
        // Lane 0 chooses move type & vertices, packs into uint2
        uint mType = 0;
        uint p0 = 0, p1 = 0; // p0 = (u<<8)|v, p1 = (x<<8)|y
        if (lane == 0) {
            uint roll = P.moveMode ? (xorshift32(rng) % 100u) : 0u;
            if (roll < 40u) {
                // Single edge flip
                uint u = xorshift32(rng) % N;
                uint v = xorshift32(rng) % (N - 1u);
                if (v >= u) v++;
                mType = 0; p0 = (u << 8) | v;
            } else if (roll < 75u) {
                // Hinge move at u: flip red (u,v) and blue (u,w)
                uint u = xorshift32(rng) % N;
                ulong redM = adj[u];
                ulong blueM = (~redM) & allMask & ~(1ul << u);
                if (redM && blueM) {
                    uint v = pickBit(redM, xorshift32(rng));
                    uint w = pickBit(blueM, xorshift32(rng));
                    mType = 1; p0 = (u << 8) | v; p1 = (u << 8) | w;
                } else {
                    uint v = xorshift32(rng) % (N - 1u);
                    if (v >= u) v++;
                    mType = 0; p0 = (u << 8) | v;
                }
            } else {
                // Degree-preserving 2-switch: red (u,v),(x,y) <-> blue (u,x),(v,y)
                uint u = xorshift32(rng) % N;
                ulong ru = adj[u];
                ulong bu = (~ru) & allMask & ~(1ul << u);
                bool ok = false;
                if (ru && bu) {
                    uint v = pickBit(ru, xorshift32(rng));
                    // x must be blue from u and != v
                    ulong candX = bu & ~(1ul << v);
                    if (candX) {
                        uint x = pickBit(candX, xorshift32(rng));
                        // y must be red from x, blue from v, and != u, v, x
                        ulong candY = adj[x] & (~adj[v]) & allMask & ~(1ul << u) & ~(1ul << v) & ~(1ul << x);
                        if (candY) {
                            uint y = pickBit(candY, xorshift32(rng));
                            mType = 2; p0 = (u << 8) | v; p1 = (x << 8) | y;
                            ok = true;
                        }
                    }
                }
                if (!ok) {
                    uint v = xorshift32(rng) % (N - 1u);
                    if (v >= u) v++;
                    mType = 0; p0 = (u << 8) | v;
                }
            }
        }
        mType = simd_broadcast_first(mType);
        p0 = simd_broadcast_first(p0);
        p1 = simd_broadcast_first(p1);

        int totDLin = 0, totDE = 0;
        uint u = p0 >> 8, v = p0 & 255u;
        uint x = p1 >> 8, y = p1 & 255u;

        if (mType == 0) {
            evalFlip(adj, deg, u, v, N, P.mode, lane, totDLin, totDE);
            uint accept = 0;
            if (lane == 0) {
                if (totDE <= 0) accept = 1;
                else {
                    float u01 = float(xorshift32(rng)) * (1.0f / 4294967296.0f);
                    if (u01 < exp(-float(totDE) / temp)) accept = 1;
                }
            }
            accept = simd_broadcast_first(accept);
            if (accept) {
                applyFlip(adj, deg, u, v, lane);
                curLin += totDLin; curE += totDE;
            }
        } else if (mType == 1) {
            // Hinge: flip (u,v) then (u,y)
            int dL1, dE1, dL2, dE2;
            evalFlip(adj, deg, u, v, N, P.mode, lane, dL1, dE1);
            applyFlip(adj, deg, u, v, lane);
            evalFlip(adj, deg, u, y, N, P.mode, lane, dL2, dE2);
            totDLin = dL1 + dL2; totDE = dE1 + dE2;
            uint accept = 0;
            if (lane == 0) {
                if (totDE <= 0) accept = 1;
                else {
                    float u01 = float(xorshift32(rng)) * (1.0f / 4294967296.0f);
                    if (u01 < exp(-float(totDE) / temp)) accept = 1;
                }
            }
            accept = simd_broadcast_first(accept);
            if (accept) {
                applyFlip(adj, deg, u, y, lane);
                curLin += totDLin; curE += totDE;
            } else {
                applyFlip(adj, deg, u, v, lane); // undo
            }
        } else {
            // 2-switch: flip (u,v), (x,y), (u,x), (v,y)
            int dL1, dE1, dL2, dE2, dL3, dE3, dL4, dE4;
            evalFlip(adj, deg, u, v, N, P.mode, lane, dL1, dE1);
            applyFlip(adj, deg, u, v, lane);
            evalFlip(adj, deg, x, y, N, P.mode, lane, dL2, dE2);
            applyFlip(adj, deg, x, y, lane);
            evalFlip(adj, deg, u, x, N, P.mode, lane, dL3, dE3);
            applyFlip(adj, deg, u, x, lane);
            evalFlip(adj, deg, v, y, N, P.mode, lane, dL4, dE4);
            totDLin = dL1 + dL2 + dL3 + dL4;
            totDE = dE1 + dE2 + dE3 + dE4;
            uint accept = 0;
            if (lane == 0) {
                if (totDE <= 0) accept = 1;
                else {
                    float u01 = float(xorshift32(rng)) * (1.0f / 4294967296.0f);
                    if (u01 < exp(-float(totDE) / temp)) accept = 1;
                }
            }
            accept = simd_broadcast_first(accept);
            if (accept) {
                applyFlip(adj, deg, v, y, lane);
                curLin += totDLin; curE += totDE;
            } else {
                // Undo in reverse
                applyFlip(adj, deg, u, x, lane);
                applyFlip(adj, deg, x, y, lane);
                applyFlip(adj, deg, u, v, lane);
            }
        }

        if (curLin < bestLin) {
            bestLin = curLin;
            if (lane == 0) bestCostBuf[tgId] = bestLin;
            for (uint i = lane; i < N; i += 32u) bestAdjBuf[size_t(tgId) * 64 + i] = adj[i];
            if (bestLin == 0) break;
        }
        temp *= cool;
    }

    for (uint i = lane; i < N; i += 32u) adjBuf[size_t(tgId) * 64 + i] = adj[i];
}
