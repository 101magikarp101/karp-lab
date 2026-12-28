// Generic Metal GPU quotient-space solver:
// Each 32-lane SIMD group runs one chain in an arbitrary cell-orbit quotient
// (up to 192 orbits, each orbit <= 6 cells). All 32 lanes evaluate 32 candidate
// orbit flips/swaps in parallel per step using exact deltaCell, then pick the
// best via simd_min (Boltzmann / Gumbel-max sampling).
#ifdef __METAL_VERSION__
#include <metal_stdlib>
using namespace metal;
#define SHARED threadgroup
#define TABLE device
#define LOCAL thread
#else
#define SHARED
#define TABLE
#define LOCAL
#endif

struct OrbitDef {
    ushort len;
    ushort cells[6]; // r * 18 + c (0..323)
    ushort pad;
};
struct QChain {
    uint a[36], best[18], key;
    uint on[6]; // bitmask of active orbits (up to 192)
    int energy, low, weight;
};
struct QMove {
    int o1, o2; // o2 == -1 for single orbit flip; else swap o1 (off) with o2 (on)
    int dE, dW, score;
};

uint mix32(uint x) {
    x = (x ^ (x >> 16)) * 0x7feb352du;
    x = (x ^ (x >> 15)) * 0x846ca68bu;
    return x ^ (x >> 16);
}
uint triples(uint k) { return (k * (k - 1) * (k - 2) * 43691u) >> 18; }

inline bool bitOn(SHARED const uint* on, int idx) {
    return (on[idx >> 5] >> (idx & 31)) & 1u;
}

// Compute exact delta for flipping single cell (r, c) in local copy of a[36]
int deltaCellLocal(LOCAL uint* a, int r, int c, int sign) {
    uint line = a[r] & ~(1u << c);
    uint other = a[18 + c] & ~(1u << r);
    uint b[18];
    int n = 0;
    for (uint x = line; x; x &= x - 1) {
        uint v = a[18 + ctz(x)] & other;
        if (popcount(v) >= 3) b[n++] = v;
    }
    int d = 0;
    for (int i = 0; i < n; i++) {
        uint vi = b[i];
        for (int j = i + 1; j < n; j++) {
            uint vij = vi & b[j];
            if (popcount(vij) < 3) continue;
            for (int k = j + 1; k < n; k++) {
                uint cnt = popcount(vij & b[k]);
                if (cnt >= 3) d += int(triples(cnt));
            }
        }
    }
    return sign * d;
}

int applyOrbitDelta(LOCAL uint* a, OrbitDef o, int sign) {
    int d = 0;
    for (int i = 0; i < int(o.len); i++) {
        int rc = int(o.cells[i]);
        int r = rc / 18, c = rc % 18;
        d += deltaCellLocal(a, r, c, sign);
        a[r] ^= 1u << c;
        a[18 + c] ^= 1u << r;
    }
    return d;
}

#ifdef __METAL_VERSION__
kernel void walkQuot(device QChain* chains [[buffer(0)]],
                     device const int* noise [[buffer(1)]],
                     device const OrbitDef* orbits [[buffer(2)]],
                     constant uint4& args [[buffer(3)]], // x=step0, y=len, z=period, w=(targetW<<16)|numOrbits
                     uint id [[threadgroup_position_in_grid]],
                     uint lane [[thread_index_in_threadgroup]]) {
    threadgroup QChain s;
    if (!lane) s = chains[id];
    threadgroup_barrier(mem_flags::mem_threadgroup);

    int numOrbits = int(args.w & 0xFFFFu);
    int targetW = int(args.w >> 16);

    for (uint j = 0; j < args.y; j++) {
        uint step = args.x + j;
        uint base = s.key + step * 33u;
        int phase = int((step % args.z) * 256u / args.z);
        // Diverse per-chain peak temp & nonlinear quench to 0
        int tPeak = 320 + int((id & 3u) * 160u); // 320..800 (T=1.25..3.125)
        int rem = max(0, 232 - phase);
        int q = (rem * rem) / 232;
        int temp = (tPeak * ((id & 4u) ? q : rem)) / 232;
        int pen = 1536 + 12 * phase; // 6.0 -> 18.0 per weight unit

        QMove mv = {-1, -1, 0, 0, 2147483647};
        if (lane == 0) {
            int oldH = 256 * s.energy + pen * abs(s.weight - targetW);
            int val = oldH + (temp > 0 ? temp * noise[mix32(base) >> 20] / 256 : 0);
            mv = {-1, -1, 0, 0, 32 * val};
        } else {
            uint z = mix32(base + lane);
            int o1 = int(z % uint(numOrbits));
            uint z2 = mix32(z);
            bool doSwap = (lane >= 9);
            if (!doSwap) {
                int sign = bitOn(s.on, o1) ? -1 : +1;
                OrbitDef od1 = orbits[o1];
                int dW = sign * int(od1.len);
                int nw = s.weight + dW;
                if (abs(nw - targetW) <= 8) {
                    uint la[36];
                    for (int k = 0; k < 36; k++) la[k] = s.a[k];
                    int dE = applyOrbitDelta(la, od1, sign);
                    int newH = 256 * (s.energy + dE) + pen * abs(nw - targetW);
                    int val = newH + (temp > 0 ? temp * noise[z2 >> 20] / 256 : 0);
                    mv = {o1, -1, dE, dW, 32 * val + int(lane)};
                }
            } else {
                int o2 = int((z2 >> 4) % uint(numOrbits));
                if (o1 != o2 && bitOn(s.on, o1) && !bitOn(s.on, o2)) {
                    OrbitDef od1 = orbits[o1], od2 = orbits[o2];
                    int dW = int(od2.len) - int(od1.len);
                    int nw = s.weight + dW;
                    if (abs(nw - targetW) <= 8) {
                        uint la[36];
                        for (int k = 0; k < 36; k++) la[k] = s.a[k];
                        int dE = applyOrbitDelta(la, od1, -1);
                        dE += applyOrbitDelta(la, od2, +1);
                        int newH = 256 * (s.energy + dE) + pen * abs(nw - targetW);
                        int val = newH + (temp > 0 ? temp * noise[mix32(z2) >> 20] / 256 : 0);
                        mv = {o1, o2, dE, dW, 32 * val + int(lane)};
                    }
                }
            }
        }
        int winner = simd_min(mv.score);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if (mv.score == winner && mv.o1 >= 0) {
            if (mv.o2 < 0) {
                OrbitDef od1 = orbits[mv.o1];
                for (int i = 0; i < int(od1.len); i++) {
                    int rc = int(od1.cells[i]);
                    int r = rc / 18, c = rc % 18;
                    s.a[r] ^= 1u << c;
                    s.a[18 + c] ^= 1u << r;
                }
                s.on[mv.o1 >> 5] ^= 1u << (mv.o1 & 31);
            } else {
                OrbitDef od1 = orbits[mv.o1], od2 = orbits[mv.o2];
                for (int i = 0; i < int(od1.len); i++) {
                    int rc = int(od1.cells[i]);
                    int r = rc / 18, c = rc % 18;
                    s.a[r] ^= 1u << c;
                    s.a[18 + c] ^= 1u << r;
                }
                for (int i = 0; i < int(od2.len); i++) {
                    int rc = int(od2.cells[i]);
                    int r = rc / 18, c = rc % 18;
                    s.a[r] ^= 1u << c;
                    s.a[18 + c] ^= 1u << r;
                }
                s.on[mv.o1 >> 5] ^= 1u << (mv.o1 & 31);
                s.on[mv.o2 >> 5] ^= 1u << (mv.o2 & 31);
            }
            s.energy += mv.dE;
            s.weight += mv.dW;
            if (s.weight >= targetW && s.energy < s.low) {
                s.low = s.energy;
                for (int i = 0; i < 18; i++) s.best[i] = s.a[i];
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (!lane) chains[id] = s;
}
#endif
