// Cooperative 32-lane SIMD Metal kernel for EXACT degree-preserving 2x2-switch SA.
// Uses the exact decomposition:
//   Delta K44(switch r1, r2, c1, c2) = Delta_{r1 \ {r2}}(c1 -> c2) + Delta_{r2 \ {r1}}(c2 -> c1)
// because R1' & R2' == R1 & R2 (no K44 containing both r1 and r2 ever changes!).
#ifdef __METAL_VERSION__
#include <metal_stdlib>
using namespace metal;
#define SHARED threadgroup
#define TABLE device
#define LOCAL thread
#define ATOMIC_U atomic_uint
inline void aadd(threadgroup atomic_uint* p, uint v) {
    atomic_fetch_add_explicit(p, v, memory_order_relaxed);
}
inline uint aload(const threadgroup atomic_uint* p) {
    return atomic_load_explicit(p, memory_order_relaxed);
}
inline void astore(threadgroup atomic_uint* p, uint v) {
    atomic_store_explicit(p, v, memory_order_relaxed);
}
#else
#define SHARED
#define TABLE
#define LOCAL
#define ATOMIC_U uint
inline void aadd(uint* p, uint v) { *p += v; }
inline uint aload(const uint* p) { return *p; }
inline void astore(uint* p, uint v) { *p = v; }
#endif

struct DChain {
    uint a[36], best[18], key;
    int energy, low;
};

struct DWork {
    uint ones[18], zeros[18], ocol[18], zcol[18];
    int d, z;
    ATOMIC_U loss[18];
    ATOMIC_U gain_all[18];
    ATOMIC_U gain_sub[100];
    // Saved results for r1 (indexed by p in x1, q in x2)
    int n1, n2;
    uint c1[18], c2[18];
    int d1[100]; // Delta_{r1 \ {r2}}(c1[p] -> c2[q])
    int d2[100]; // Delta_{r2 \ {r1}}(c2[q] -> c1[p])
};

uint mix32(uint x) {
    x = (x ^ (x >> 16)) * 0x7feb352du;
    x = (x ^ (x >> 15)) * 0x846ca68bu;
    return x ^ (x >> 16);
}
uint triples(uint k) { return (k * (k - 1) * (k - 2) * 43691u) >> 18; }

// Compute all swap deltas on row r, ignoring row skipR, for ones in mask1 (subset of a[r])
// and zeros in mask0 (subset of ~a[r]).
// Note: we need ALL ones of a[r] to form triples!
// Specifically:
//   ones[0..d-1] = all 1-bits of a[r] (with mask1 bits placed at indices 0..nA-1, others at nA..d-1)
//   zeros[0..nB-1] = bits of mask0
// Then:
//   loss[p] for p < nA = # of K44 containing (r, ones[p]) and NOT skipR
//   gain_all[q] for q < nB = # of K44 formed by adding (r, zeros[q]) (with all of a[r]) and NOT skipR
//   gain_sub[p*nB + q] for p < nA, q < nB = # of those K44 that ALSO use ones[p]
// So Delta_{r \ {skipR}}(ones[p] -> zeros[q]) = gain_all[q] - gain_sub[p*nB + q] - loss[p].
#ifdef __METAL_VERSION__
void evalRowSwaps(uint lane, SHARED const DChain& s, SHARED DWork& w,
                  TABLE const ushort* tOff, TABLE const uint* tTab,
                  uint r, uint skipR, uint mask1, uint mask0) {
    uint rowMask = s.a[r];
    uint skipBit = ~(1u << skipR) & ~(1u << r);
    uint rest1 = rowMask & ~mask1;
    // Extract mask1 -> ones[0..nA-1], rest1 -> ones[nA..d-1], mask0 -> zeros[0..nB-1]
    uint nA = popcount(mask1);
    uint nR = popcount(rest1);
    uint d = nA + nR;
    uint nB = popcount(mask0);
    if (lane < 18u) {
        uint bit = 1u << lane;
        uint pre = bit - 1u;
        if (mask1 & bit) {
            uint pos = popcount(mask1 & pre);
            w.ones[pos] = lane;
            w.ocol[pos] = s.a[18u + lane] & skipBit;
        } else if (rest1 & bit) {
            uint pos = nA + popcount(rest1 & pre);
            w.ones[pos] = lane;
            w.ocol[pos] = s.a[18u + lane] & skipBit;
        }
        if (mask0 & bit) {
            uint pos = popcount(mask0 & pre);
            w.zeros[pos] = lane;
            w.zcol[pos] = s.a[18u + lane] & skipBit;
        }
    }
    if (lane == 0u) { w.d = int(d); w.z = int(nB); }
    uint nSub = nA * nB;
    if (lane < nA) astore(&w.loss[lane], 0u);
    if (lane < nB) astore(&w.gain_all[lane], 0u);
    for (uint i = lane; i < nSub; i += 32u) astore(&w.gain_sub[i], 0u);
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint off = tOff[d], cnt = tOff[d + 1] - off;
    uint prevK = 99u;
    uint colK = 0u;
    for (uint ti = lane; ti < cnt; ti += 32u) {
        uint pk = tTab[off + ti];
        uint i = pk & 31u, j = (pk >> 5) & 31u, k = (pk >> 10) & 31u;
        if (k != prevK) { colK = w.ocol[k]; prevK = k; }
        uint inter = w.ocol[i] & w.ocol[j] & colK;
        if (popcount(inter) < 3u) continue;
        // Gain: any q in 0..nB-1
        for (uint q = 0; q < nB; q++) {
            uint g = popcount(inter & w.zcol[q]);
            if (g >= 3u) {
                uint t = triples(g);
                aadd(&w.gain_all[q], t);
                if (i < nA) aadd(&w.gain_sub[i * nB + q], t);
                if (j < nA) aadd(&w.gain_sub[j * nB + q], t);
                if (k < nA) aadd(&w.gain_sub[k * nB + q], t);
            }
        }
        // Loss: any l > k in 0..d-1 (only need to accumulate into loss[idx] if idx < nA)
        // Wait: if i >= nA, then since i < j < k < l, NONE of i,j,k,l is < nA!
        if (i < nA) {
            for (uint l = k + 1; l < d; l++) {
                uint c = popcount(inter & w.ocol[l]);
                if (c >= 3u) {
                    uint t = triples(c);
                    aadd(&w.loss[i], t);
                    if (j < nA) aadd(&w.loss[j], t);
                    if (k < nA) aadd(&w.loss[k], t);
                    if (l < nA) aadd(&w.loss[l], t);
                }
            }
        }
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
}

kernel void runDeg(device DChain* chains [[buffer(0)]],
                   device const int* noise [[buffer(1)]],
                   device const uint* param [[buffer(2)]],
                   device const ushort* tOff [[buffer(3)]],
                   device const uint* tTab [[buffer(4)]],
                   uint gid [[threadgroup_position_in_grid]],
                   uint lane [[thread_index_in_threadgroup]]) {
    uint start = param[0], steps = param[1], period = param[2], baseT = param[3];
    threadgroup DChain s;
    threadgroup DWork w;
    for (uint i = lane; i < 36u; i += 32u) s.a[i] = chains[gid].a[i];
    if (lane < 18u) s.best[lane] = chains[gid].best[lane];
    if (lane == 0u) {
        s.key = chains[gid].key;
        s.energy = chains[gid].energy;
        s.low = chains[gid].low;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    for (uint step = start; step < start + steps; step++) {
        uint phase = ((step % period) * 256u) / period;
        uint rem = (phase < 232u) ? (232u - phase) : 0u;
        uint q = (rem * rem) / 232u;
        uint curve = (gid >> 2) & 3u;
        uint frac = (curve == 0u) ? rem : (curve == 1u) ? q : (curve == 2u) ? (rem + q) / 2u : (q * rem) / 232u;
        int tPeak = int(baseT) + int((gid & 3u) * 80u);
        int temp = (tPeak * int(frac)) / 232;

        uint base = mix32(s.key ^ (step * 0x9e3779b9u));
        uint r1 = base % 18u;
        uint r2 = (r1 + 1u + ((base >> 8) % 17u)) % 18u;
        uint x1 = s.a[r1] & ~s.a[r2];
        uint x2 = s.a[r2] & ~s.a[r1];
        uint n1 = popcount(x1), n2 = popcount(x2);
        if (n1 == 0u || n2 == 0u) continue;

        // Half-step 1: r1 without r2, swapping c1 in x1 -> c2 in x2
        evalRowSwaps(lane, s, w, tOff, tTab, r1, r2, x1, x2);
        uint tot = n1 * n2;
        if (lane < n1) w.c1[lane] = w.ones[lane];
        if (lane < n2) w.c2[lane] = w.zeros[lane];
        for (uint idx = lane; idx < tot; idx += 32u) {
            uint p = idx / n2, qq = idx % n2;
            w.d1[idx] = int(aload(&w.gain_all[qq])) - int(aload(&w.gain_sub[idx])) - int(aload(&w.loss[p]));
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        // Half-step 2: r2 without r1, swapping c2 in x2 -> c1 in x1
        evalRowSwaps(lane, s, w, tOff, tTab, r2, r1, x2, x1);
        for (uint idx = lane; idx < tot; idx += 32u) {
            uint p = idx / n2, qq = idx % n2;
            // In half-step 2, ones[qq] = c2[qq], zeros[p] = c1[p], sub index is qq*n1 + p
            w.d2[idx] = int(aload(&w.gain_all[p])) - int(aload(&w.gain_sub[qq * n1 + p])) - int(aload(&w.loss[qq]));
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        // Pick best move (mv == 0 is stay put; mv == 1..tot is switch idx = mv - 1)
        int bestScore = 2147483647;
        int bestMv = 0;
        int bestDelta = 0;
        uint totalMv = tot + 1u;
        for (uint mv = lane; mv < totalMv; mv += 32u) {
            int delta = (mv == 0u) ? 0 : (w.d1[mv - 1u] + w.d2[mv - 1u]);
            int sc = (delta << 8) + ((noise[mix32(base ^ (mv * 0x85ebca6bu)) & 4095u] * temp) >> 8);
            if (sc < bestScore || (sc == bestScore && int(mv) < bestMv)) {
                bestScore = sc;
                bestMv = int(mv);
                bestDelta = delta;
            }
        }
        for (uint off = 16u; off > 0u; off >>= 1) {
            int os = simd_shuffle_down(bestScore, off);
            int om = simd_shuffle_down(bestMv, off);
            int od = simd_shuffle_down(bestDelta, off);
            if (os < bestScore || (os == bestScore && om < bestMv)) {
                bestScore = os; bestMv = om; bestDelta = od;
            }
        }
        if (lane == 0u && bestMv > 0) {
            uint idx = uint(bestMv - 1);
            uint c1 = w.c1[idx / n2], c2 = w.c2[idx % n2];
            uint m = (1u << c1) | (1u << c2);
            s.a[r1] ^= m;
            s.a[r2] ^= m;
            uint rm = (1u << r1) | (1u << r2);
            s.a[18u + c1] ^= rm;
            s.a[18u + c2] ^= rm;
            s.energy += bestDelta;
            if (s.energy < s.low) {
                s.low = s.energy;
                for (int i = 0; i < 18; i++) s.best[i] = s.a[i];
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }

    for (uint i = lane; i < 36u; i += 32u) chains[gid].a[i] = s.a[i];
    if (lane < 18u) chains[gid].best[lane] = s.best[lane];
    if (lane == 0u) {
        chains[gid].energy = s.energy;
        chains[gid].low = s.low;
    }
}
#endif
