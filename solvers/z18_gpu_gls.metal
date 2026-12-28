// Cooperative 32-lane SIMD Metal Guided Local Search (GLS / Breakout):
// - Same 30M chain-steps/s balanced C(d,3) triple table + SIMD bit extraction as v4.
// - Maintains per-cell breakout penalty uchar cellPen[324] in threadgroup memory.
// - Whenever a chain stalls at low energy (energy <= 24), bumps cellPen on every
//   1-bit of the current line that has loss[p] > 0 (participating in a K_{4,4}),
//   pushing the chain out of stubborn glass basins without melting the whole matrix.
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

struct GLSChain {
    uint a[36], best[18], key;
    int energy, low, gap, stall;
    uchar cellPen[324];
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
inline int cellIdx(uint r, uint c) {
    return (r < 18u) ? int(r * 18u + c) : int(c * 18u + (r - 18u));
}

void applyMove(SHARED GLSChain& s, uint r, Move m) {
    s.a[r] ^= m.mask;
    for (uint x = m.mask; x; x &= x - 1) s.a[(r < 18 ? 18 : 0) + ctz(x)] ^= 1u << (r % 18);
    s.energy += m.delta;
    s.gap += m.change;
    if (!s.gap && s.energy < s.low) {
        s.low = s.energy;
        s.stall = 0;
        for (int i = 0; i < 18; i++) s.best[i] = s.a[i];
    } else {
        s.stall++;
    }
}

struct Work {
    uint ones[18], zeros[18], other[18], zcol[18];
    int d, z;
    ATOMIC_U loss[18];
    ATOMIC_U gain_all[18];
    ATOMIC_U gain_sub[100];
};

Move evalGLSMove(SHARED const GLSChain& s, SHARED const Work& w, TABLE const int* noise,
                 uint base, uint r, int mv, int temp, int penalty, int penScale, int maxGap) {
    int d = w.d, z = w.z;
    uint x = 0, y = 0;
    int delta = 0, change = 0, penDiff = 0;
    if (mv == 0) {
        // stay put
    } else if (mv <= d) {
        if (s.gap >= maxGap) return {0, 0, 0, 2147483647};
        int p = mv - 1;
        uint c1 = w.ones[p];
        x = 1u << c1;
        delta = -int(aload(&w.loss[p]));
        change = 1;
        penDiff = -int(s.cellPen[cellIdx(r, c1)]);
    } else if (mv <= d + z) {
        if (s.gap <= 0) return {0, 0, 0, 2147483647};
        int m = mv - 1 - d;
        uint c2 = w.zeros[m];
        y = 1u << c2;
        delta = int(aload(&w.gain_all[m]));
        change = -1;
        penDiff = int(s.cellPen[cellIdx(r, c2)]);
    } else {
        int idx = mv - 1 - d - z;
        int p = idx / z, m = idx % z;
        uint c1 = w.ones[p], c2 = w.zeros[m];
        x = 1u << c1;
        y = 1u << c2;
        delta = int(aload(&w.gain_all[m])) - int(aload(&w.gain_sub[p * z + m])) - int(aload(&w.loss[p]));
        change = 0;
        penDiff = int(s.cellPen[cellIdx(r, c2)]) - int(s.cellPen[cellIdx(r, c1)]);
    }
    int value = 256 * clamp(delta, -10000, 10000) + penalty * change + penScale * penDiff;
    if (temp > 0) value += temp * noise[mix32(base + uint(mv)) >> 20] / 256;
    return {x | y, delta, change, 128 * value + mv};
}

#ifdef __METAL_VERSION__
kernel void walkGLS(device GLSChain* chains [[buffer(0)]],
                    device const int* noise [[buffer(1)]],
                    constant uint4& args [[buffer(2)]], // x=step0, y=len, z=period, w=penScale
                    device const uchar4* tripleTable [[buffer(3)]],
                    uint id [[threadgroup_position_in_grid]],
                    uint lane [[thread_index_in_threadgroup]]) {
    threadgroup GLSChain s;
    threadgroup Work w;
    if (!lane) {
        for (int i = 0; i < 36; i++) s.a[i] = chains[id].a[i];
        for (int i = 0; i < 18; i++) s.best[i] = chains[id].best[i];
        s.key = chains[id].key;
        s.energy = chains[id].energy;
        s.low = chains[id].low;
        s.gap = chains[id].gap;
        s.stall = chains[id].stall;
    }
    for (int i = int(lane); i < 324; i += 32) s.cellPen[i] = chains[id].cellPen[i];
    threadgroup_barrier(mem_flags::mem_threadgroup);

    int penScale = int(args.w) ? int(args.w) : (32 + int((id & 3u) * 32u)); // 32, 64, 96, 128
    int maxGap = 6;

    for (uint j = 0; j < args.y; j++) {
        uint step = args.x + j;
        uint base = s.key + step * 129u;
        uint r = mix32(base) % 36u;
        int phase = int((step % args.z) * 256u / args.z);
        int rem = max(0, 224 - phase);
        int temp = (260 * rem * rem) / (224 * 224); // quadratic cool to 0, stays cool for breakout!
        int penalty = 1792 + 8 * phase;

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

        // GLS Breakout: if stalled > 64 steps at low energy, bump cellPen on conflicting 1-bits
        if (s.stall > 64 && s.energy <= 28 && (step & 7u) == 0u) {
            if (int(lane) < d && aload(&w.loss[lane]) > 0u) {
                int ci = cellIdx(r, w.ones[lane]);
                uchar cur = s.cellPen[ci];
                if (cur < 200) s.cellPen[ci] = cur + 1;
            }
        }
        // Periodic gentle decay every 512 steps
        if ((step & 511u) == 511u) {
            for (int i = int(lane); i < 324; i += 32) s.cellPen[i] >>= 1;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        int nmoves = 1 + d + z + dz;
        Move best = {0, 0, 0, 2147483647};
        for (int mv = int(lane); mv < nmoves; mv += 32) {
            Move cur = evalGLSMove(s, w, noise, base + 1, r, mv, temp, penalty, penScale, maxGap);
            if (cur.score < best.score) best = cur;
        }
        int winner = simd_min(best.score);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if (best.score == winner) applyMove(s, r, best);
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (!lane) {
        for (int i = 0; i < 36; i++) chains[id].a[i] = s.a[i];
        for (int i = 0; i < 18; i++) chains[id].best[i] = s.best[i];
        chains[id].key = s.key;
        chains[id].energy = s.energy;
        chains[id].low = s.low;
        chains[id].gap = s.gap;
        chains[id].stall = s.stall;
    }
    for (int i = int(lane); i < 324; i += 32) chains[id].cellPen[i] = s.cellPen[i];
}
#endif
