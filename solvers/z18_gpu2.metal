// Cooperative 32-lane SIMD Metal kernel: evaluates ALL moves on the chosen line
// (every swap, deletion, insertion, and stay-put) by sharing the O(d^3) triple
// intersections across the 32 lanes. CPU compiles the same helpers for exact parity.
#ifdef __METAL_VERSION__
#include <metal_stdlib>
using namespace metal;
#define SHARED threadgroup
#define TABLE device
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
#define ATOMIC_U uint
inline void aadd(uint* p, uint v) { *p += v; }
inline uint aload(const uint* p) { return *p; }
inline void astore(uint* p, uint v) { *p = v; }
#endif

struct Chain {
    uint a[36], best[18], key;
    int energy, low, gap;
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
    ATOMIC_U gain_sub[324];
};

// Score move index mv in [0, 1 + d + z + d*z).
// Returns Move with score = INT_MAX if move is illegal (gap out of bounds).
Move evalMove(SHARED const Chain& s, SHARED const Work& w, TABLE const int* noise,
              uint base, uint r, int mv, int temp, int penalty, int spread) {
    int d = w.d, z = w.z;
    uint x = 0, y = 0;
    int delta = 0, change = 0;
    if (mv == 0) {
        // stay put
    } else if (mv <= d) {
        if (s.gap >= 4) return {0, 0, 0, 2147483647};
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
        delta = int(aload(&w.gain_all[m])) - int(aload(&w.gain_sub[p * 18 + m])) - int(aload(&w.loss[p]));
        change = 0;
    }
    int value = 256 * clamp(delta, -10000, 10000) + penalty * change;
    if (temp > 0) value += temp * noise[mix32(base + uint(mv)) >> 20] / 256;
    if (spread) {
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
        value += spread * diff;
    }
    return {x | y, delta, change, 128 * value + mv};
}

#ifdef __METAL_VERSION__
kernel void walk(device Chain* chains [[buffer(0)]],
                 device const int* noise [[buffer(1)]],
                 constant uint4& args [[buffer(2)]],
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
        int phase = int((step % args.z) * 256u / args.z);
        // Cool from 320 down to 0 (last ~9% of each period is pure greedy quench)
        int temp = max(0, 320 - (phase * 352) / 256);
        int penalty = 1792 + 7 * phase;
        int spread = int(args.w);

        if (!lane) {
            uint line = s.a[r];
            threadgroup const uint* col = s.a + (r < 18 ? 18 : 0);
            uint selfBit = ~(1u << (r % 18));
            int d = 0, z = 0;
            for (uint bit = 0; bit < 18; bit++) {
                if ((line >> bit) & 1u) {
                    w.ones[d] = bit;
                    w.other[d] = col[bit] & selfBit;
                    d++;
                } else {
                    w.zeros[z] = bit;
                    w.zcol[z] = col[bit];
                    z++;
                }
            }
            w.d = d;
            w.z = z;
        }
        if (lane < 18) {
            astore(&w.loss[lane], 0);
            astore(&w.gain_all[lane], 0);
        }
        for (int idx = int(lane); idx < 324; idx += 32) astore(&w.gain_sub[idx], 0);
        threadgroup_barrier(mem_flags::mem_threadgroup);

        int d = w.d, z = w.z;
        int npairs = d * (d - 1) / 2;
        for (int p = int(lane); p < npairs; p += 32) {
            // Decode 0 <= ii < jj < d from p = jj*(jj-1)/2 + ii
            int jj = 1;
            while (jj * (jj + 1) / 2 <= p) jj++;
            int ii = p - jj * (jj - 1) / 2;
            uint pij = w.other[ii] & w.other[jj];
            if (popcount(pij) < 3) continue;
            for (int k = jj + 1; k < d; k++) {
                uint pijk = pij & w.other[k];
                if (popcount(pijk) < 3) continue;
                for (int e = k + 1; e < d; e++) {
                    uint c = popcount(pijk & w.other[e]);
                    if (c >= 3) {
                        uint v = triples(c);
                        aadd(&w.loss[ii], v);
                        aadd(&w.loss[jj], v);
                        aadd(&w.loss[k], v);
                        aadd(&w.loss[e], v);
                    }
                }
                for (int m = 0; m < z; m++) {
                    uint c = popcount(pijk & w.zcol[m]);
                    if (c >= 3) {
                        uint v = triples(c);
                        aadd(&w.gain_all[m], v);
                        aadd(&w.gain_sub[ii * 18 + m], v);
                        aadd(&w.gain_sub[jj * 18 + m], v);
                        aadd(&w.gain_sub[k * 18 + m], v);
                    }
                }
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        int nmoves = 1 + d + z + d * z;
        Move best = {0, 0, 0, 2147483647};
        for (int mv = int(lane); mv < nmoves; mv += 32) {
            Move cur = evalMove(s, w, noise, base + 1, r, mv, temp, penalty, spread);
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
