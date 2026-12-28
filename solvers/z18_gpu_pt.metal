// Cooperative 32-lane SIMD Metal kernel for Parallel Tempering (Replica Exchange):
// - Same 2.87B-moves/s balanced C(d,3) triple table + parallel SIMD extraction as v4.
// - Each chain runs at its own fixed (temp, penalty, spread, maxGap) stored in Chain,
//   and the host performs exact Metropolis replica exchanges between adjacent
//   temperatures every batch (zero GPU overhead, breaks spin-glass plateaus).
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

struct Chain {
    uint a[36], best[18], key;
    int energy, low, gap;
    int temp, penalty, spread, maxGap;
};
struct Move {
    uint mask;
    int delta, change, score;
};

uint mix32(uint x) {
    x = (x ^ (x >> 16)) * 0x7feb352du;
    x = (x ^ (x >> 15)) * 0x846ca68bu;
    return x ^ (x >> 16);
}
uint triples(uint k) { return (k * (k - 1) * (k - 2) * 43691u) >> 18; }
int degreeCost(int d) {
    int e = abs(d - 11);
    return e <= 1 ? -e : 3 * (e - 1);
}

void applyMove(SHARED Chain& s, uint r, Move m) {
    s.a[r] ^= m.mask;
    for (uint x = m.mask; x; x &= x - 1) s.a[(r < 18 ? 18 : 0) + ctz(x)] ^= 1u << (r % 18);
    s.energy += m.delta;
    s.gap += m.change;
    if (!s.gap && s.energy < s.low) {
        s.low = s.energy;
        for (int i = 0; i < 18; i++) s.best[i] = s.a[i];
    }
}

struct Work {
    uint ones[18], zeros[18], other[18], zcol[18];
    int d, z;
    ATOMIC_U loss[18];
    ATOMIC_U gain_all[18];
    ATOMIC_U gain_sub[100];
};

Move evalMove(SHARED const Chain& s, SHARED const Work& w, TABLE const int* noise,
              uint base, uint r, int mv) {
    int d = w.d, z = w.z;
    uint x = 0, y = 0;
    int delta = 0, change = 0;
    if (mv == 0) {
        // stay put
    } else if (mv <= d) {
        if (s.gap >= s.maxGap) return {0, 0, 0, 2147483647};
        int p = mv - 1;
        x = 1u << w.ones[p];
        delta = -int(aload(&w.loss[p]));
        change = 1;
    } else if (mv <= d + z) {
        if (s.gap <= 0) return {0, 0, 0, 2147483647};
        int m = mv - 1 - d;
        y = 1u << w.zeros[m];
        delta = int(aload(&w.gain_all[m]));
        change = -1;
    } else {
        int idx = mv - 1 - d - z;
        int p = idx / z, m = idx % z;
        x = 1u << w.ones[p];
        y = 1u << w.zeros[m];
        delta = int(aload(&w.gain_all[m])) - int(aload(&w.gain_sub[p * z + m])) - int(aload(&w.loss[p]));
        change = 0;
    }
    int value = 256 * clamp(delta, -10000, 10000) + s.penalty * change;
    if (s.temp > 0) value += s.temp * noise[mix32(base + uint(mv)) >> 20] / 256;
    if (s.spread) {
        SHARED const uint* col = s.a + (r < 18 ? 18 : 0);
        int diff = degreeCost(d - change) - degreeCost(d);
        if (x) {
            int old = popcount(col[ctz(x)]);
            diff += degreeCost(old - 1) - degreeCost(old);
        }
        if (y) {
            int old = popcount(col[ctz(y)]);
            diff += degreeCost(old + 1) - degreeCost(old);
        }
        value += s.spread * diff;
    }
    return {x | y, delta, change, 128 * value + mv};
}

#ifdef __METAL_VERSION__
kernel void walk(device Chain* chains [[buffer(0)]],
                 device const int* noise [[buffer(1)]],
                 constant uint2& args [[buffer(2)]],
                 device const uchar4* tripleTable [[buffer(3)]],
                 uint id [[threadgroup_position_in_grid]],
                 uint lane [[thread_index_in_threadgroup]]) {
    threadgroup Chain s;
    threadgroup Work w;
    if (!lane) s = chains[id];
    threadgroup_barrier(mem_flags::mem_threadgroup);

    for (uint j = 0; j < args.y; j++) {
        uint step = args.x + j;
        uint base = s.key + step * 129u;
        uint r = mix32(base) % 36u;

        uint line = s.a[r];
        int d = int(popcount(line));
        int z = 18 - d;
        int dz = d * z;
        if (lane < 18) {
            threadgroup const uint* col = s.a + (r < 18 ? 18 : 0);
            uint selfBit = ~(1u << (r % 18));
            uint maskBelow = (1u << lane) - 1u;
            if ((line >> lane) & 1u) {
                int pos = int(popcount(line & maskBelow));
                w.ones[pos] = lane;
                w.other[pos] = col[lane] & selfBit;
            } else {
                int pos = int(popcount((262143u ^ line) & maskBelow));
                w.zeros[pos] = lane;
                w.zcol[pos] = col[lane];
            }
            astore(&w.loss[lane], 0);
            astore(&w.gain_all[lane], 0);
        }
        if (!lane) { w.d = d; w.z = z; }
        for (int idx = int(lane); idx < dz; idx += 32) astore(&w.gain_sub[idx], 0);
        threadgroup_barrier(mem_flags::mem_threadgroup);

        int ntriples = int(triples(uint(d)));
        for (int t = int(lane); t < ntriples; t += 32) {
            uchar4 tr = tripleTable[t];
            int ii = tr.x, jj = tr.y, kk = tr.z;
            uint pijk = w.other[ii] & w.other[jj] & w.other[kk];
            if (popcount(pijk) < 3) continue;
            for (int e = kk + 1; e < d; e++) {
                uint c = popcount(pijk & w.other[e]);
                if (c >= 3) {
                    uint v = triples(c);
                    aadd(&w.loss[ii], v);
                    aadd(&w.loss[jj], v);
                    aadd(&w.loss[kk], v);
                    aadd(&w.loss[e], v);
                }
            }
            for (int m = 0; m < z; m++) {
                uint c = popcount(pijk & w.zcol[m]);
                if (c >= 3) {
                    uint v = triples(c);
                    aadd(&w.gain_all[m], v);
                    aadd(&w.gain_sub[ii * z + m], v);
                    aadd(&w.gain_sub[jj * z + m], v);
                    aadd(&w.gain_sub[kk * z + m], v);
                }
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        int nmoves = 1 + d + z + dz;
        Move best = {0, 0, 0, 2147483647};
        for (int mv = int(lane); mv < nmoves; mv += 32) {
            Move cur = evalMove(s, w, noise, base + 1, r, mv);
            if (cur.score < best.score) best = cur;
        }
        int winner = simd_min(best.score);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if (best.score == winner) applyMove(s, r, best);
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (!lane) chains[id] = s;
}
#endif
