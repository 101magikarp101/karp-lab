// Metal GPU batched exact leaf filter v3: TWO-KERNEL SPLIT (dramatically lower register pressure!)
// Kernel 1: selectCores11 — enumerates up to MAX_OPT=256 valid outside-column supports per leaf.
// Kernel 2: packCores11   — builds forbidden-quadruple adjacency & checks packing of excess >= 6 in 7 slots.
// Outputs:
//   out[gid] = 0 : PROVEN no valid outside-column packing of excess >= 6 in 7 slots
//   out[gid] = 1 : POSSIBLE packing survivor (CPU replays exact complete())
//   out[gid] = 2 : OVERFLOW (nOpt > MAX_OPT -> CPU replays exact complete())
#include <metal_stdlib>
using namespace metal;

constant uint MAX_OPT = 256;
constant uint MW = 4; // 4 * 64 = 256
constant uint WIDTH = 11;
constant uint NEED = 6;
constant uint SLOTS = 7;

struct Frame {
    uint mask;
    uint one[6], two[6], three[6];
    uchar i, n;
};

kernel void selectCores11(device const ushort* cores [[buffer(0)]],
                          device const uint* triples [[buffer(1)]],
                          device uint* optBuf [[buffer(2)]],
                          device ushort* optCnt [[buffer(3)]],
                          device uchar* out [[buffer(4)]],
                          device const uint* params [[buffer(5)]],
                          uint gid [[thread_position_in_grid]]) {
    uint N = params[0];
    if (gid >= N) return;
    uint rows[17];
    uint base = gid * 17;
    for (uint i = 0; i < 17; i++) rows[i] = cores[base + i];

    uint on[12][6], tw[12][6], th[12][6], fr[12][6];
    for (uint w = 0; w < 6; w++) { on[0][w] = 0; tw[0][w] = 0; th[0][w] = 0; fr[0][w] = 0; }
    for (uint i = 0; i < 11; i++) {
        uint tb = rows[i] * 6;
        for (uint w = 0; w < 6; w++) {
            uint t = triples[tb + w];
            on[i + 1][w] = on[i][w] | t;
            tw[i + 1][w] = tw[i][w] | (on[i][w] & t);
            th[i + 1][w] = th[i][w] | (tw[i][w] & t);
            fr[i + 1][w] = fr[i][w] | (th[i][w] & t);
        }
    }

    device uint* opt = optBuf + size_t(gid) * MAX_OPT;
    uint nOpt = 0;
    uint maxSz = 0;
    Frame stk[18];
    int sp = 0;
    stk[0].i = 17; stk[0].n = 0; stk[0].mask = 0;
    for (uint w = 0; w < 6; w++) { stk[0].one[w] = 0; stk[0].two[w] = 0; stk[0].three[w] = 0; }

    while (sp >= 0) {
        int i = int(stk[sp].i);
        int n = int(stk[sp].n);
        if (i == 0 || n + i < 11) { sp--; continue; }
        if (n + i == 11) {
            uint bad = 0;
            for (uint w = 0; w < 6; w++) {
                bad |= fr[i][w] | (on[i][w] & stk[sp].three[w]) | (tw[i][w] & stk[sp].two[w]) | (th[i][w] & stk[sp].one[w]);
            }
            if (bad == 0) {
                uint m = stk[sp].mask | ((1u << i) - 1u);
                if (nOpt >= MAX_OPT) { out[gid] = 2; optCnt[gid] = 0; return; }
                opt[nOpt++] = m;
                uint sz = popcount(m);
                if (sz > maxSz) maxSz = sz;
            }
            sp--;
            continue;
        }
        i--;
        stk[sp].i = uchar(i);
        uint tb = rows[i] * 6;
        uint bad = 0;
        for (uint w = 0; w < 6; w++) bad |= (triples[tb + w] & stk[sp].three[w]);
        if (bad != 0) continue;
        uint nm = stk[sp].mask | (1u << i);
        int nn = n + 1;
        if (nn >= 11) {
            if (nOpt >= MAX_OPT) { out[gid] = 2; optCnt[gid] = 0; return; }
            opt[nOpt++] = nm;
            if (uint(nn) > maxSz) maxSz = uint(nn);
        }
        int nsp = sp + 1;
        stk[nsp].i = uchar(i);
        stk[nsp].n = uchar(nn);
        stk[nsp].mask = nm;
        for (uint w = 0; w < 6; w++) {
            uint t = triples[tb + w];
            uint o = stk[sp].one[w];
            uint twv = stk[sp].two[w];
            uint thv = stk[sp].three[w];
            stk[nsp].one[w] = o | t;
            stk[nsp].two[w] = twv | (o & t);
            stk[nsp].three[w] = thv | (twv & t);
        }
        sp = nsp;
    }

    if (nOpt == 0) { out[gid] = 0; optCnt[gid] = 0; return; }
    uint maxG = maxSz - 10u;
    if (maxG * SLOTS < NEED) { out[gid] = 0; optCnt[gid] = 0; return; }
    if (maxG >= NEED) { out[gid] = 1; optCnt[gid] = 0; return; }
    optCnt[gid] = ushort(nOpt);
    out[gid] = 3; // pending Kernel 2
}

inline bool checkPack64(device const uint* opt, uint n, const thread uint* cols) {
    ulong adj64[64];
    ulong inRow[17];
    uchar gains[64];
    for (uint r = 0; r < 17u; r++) inRow[r] = 0ul;
    ulong allM = (n == 64u) ? ~0ul : ((1ul << n) - 1ul);
    for (uint i = 0; i < n; i++) {
        uint oi = opt[i];
        gains[i] = uchar(popcount(oi) - 10);
        adj64[i] = allM;
        ulong bit = 1ul << i;
        for (uint x = oi; x; x &= x - 1u) inRow[ctz(x)] |= bit;
    }
    for (uint a = 1; a < WIDTH; a++) {
        for (uint b = 0; b < a; b++) {
            uint pm = cols[a] & cols[b];
            if (popcount(pm) < 4) continue;
            uchar idx[17]; uint len = 0;
            for (uint x = pm; x; x &= x - 1u) idx[len++] = uchar(ctz(x));
            for (uint i0 = 0; i0 < len; i0++) {
                ulong r0 = inRow[idx[i0]];
                for (uint i1 = i0 + 1; i1 < len; i1++) {
                    ulong ab = r0 & inRow[idx[i1]];
                    if (!ab) continue;
                    for (uint i2 = i1 + 1; i2 < len; i2++) {
                        ulong abc = ab & inRow[idx[i2]];
                        if (!abc) continue;
                        for (uint i3 = i2 + 1; i3 < len; i3++) {
                            ulong q = abc & inRow[idx[i3]];
                            if (!q) continue;
                            ulong nq = ~q;
                            for (ulong bits = q; bits; bits &= bits - 1ul) {
                                adj64[ctz(bits)] &= nq;
                            }
                        }
                    }
                }
            }
        }
    }
    ulong stkCand[8];
    uchar stkLeft[8];
    uchar stkSlots[8];
    int sp = 0;
    stkCand[0] = allM; stkLeft[0] = NEED; stkSlots[0] = SLOTS;
    while (sp >= 0) {
        ulong cand = stkCand[sp];
        int left = int(stkLeft[sp]);
        int slots = int(stkSlots[sp]);
        if (!cand || slots == 0) { sp--; continue; }
        int i = 63 - clz(cand);
        int g = int(gains[i]);
        if (g * slots < left) { sp--; continue; }
        if (g >= left) return true;
        stkCand[sp] = cand ^ (1ul << i);
        if (slots == 1) continue;
        ulong maskHi = (i == 63) ? ~0ul : ((1ul << (i + 1)) - 1ul);
        ulong nxt = cand & maskHi & adj64[i];
        if (!nxt) continue;
        if (g * (slots - 1) < left - g || (g == 1 && int(popcount(nxt)) < left - 1)) continue;
        sp++;
        stkCand[sp] = nxt;
        stkLeft[sp] = uchar(left - g);
        stkSlots[sp] = uchar(slots - 1);
    }
    return false;
}

inline bool checkPack256(device const uint* opt, device ulong* adj, uint n, const thread uint* cols) {
    uint curW = (n + 63u) >> 6;
    ulong inRow[17][MW];
    uchar gains[MAX_OPT];
    for (uint r = 0; r < 17u; r++)
        for (uint w = 0; w < curW; w++) inRow[r][w] = 0ul;
    for (uint i = 0; i < n; i++) {
        uint oi = opt[i];
        gains[i] = uchar(popcount(oi) - 10);
        uint iw = i >> 6;
        ulong bit = 1ul << (i & 63u);
        for (uint x = oi; x; x &= x - 1u) inRow[ctz(x)][iw] |= bit;
    }
    ulong allM[MW];
    for (uint w = 0; w < MW; w++) allM[w] = 0ul;
    for (uint w = 0; w + 1u < curW; w++) allM[w] = ~0ul;
    uint rem = n & 63u;
    allM[curW - 1u] = rem ? ((1ul << rem) - 1ul) : ~0ul;
    for (uint i = 0; i < n; i++)
        for (uint w = 0; w < curW; w++) adj[i * MW + w] = allM[w];

    for (uint a = 1; a < WIDTH; a++) {
        for (uint b = 0; b < a; b++) {
            uint pm = cols[a] & cols[b];
            if (popcount(pm) < 4) continue;
            uchar idx[17]; uint len = 0;
            for (uint x = pm; x; x &= x - 1u) idx[len++] = uchar(ctz(x));
            for (uint i0 = 0; i0 < len; i0++) {
                uint r0 = idx[i0];
                for (uint i1 = i0 + 1; i1 < len; i1++) {
                    uint r1 = idx[i1];
                    ulong ab[MW]; bool any = false;
                    for (uint w = 0; w < curW; w++) { ab[w] = inRow[r0][w] & inRow[r1][w]; any |= (ab[w] != 0ul); }
                    if (!any) continue;
                    for (uint i2 = i1 + 1; i2 < len; i2++) {
                        uint r2 = idx[i2];
                        ulong abc[MW]; bool any2 = false;
                        for (uint w = 0; w < curW; w++) { abc[w] = ab[w] & inRow[r2][w]; any2 |= (abc[w] != 0ul); }
                        if (!any2) continue;
                        for (uint i3 = i2 + 1; i3 < len; i3++) {
                            uint r3 = idx[i3];
                            ulong q[MW], nq[MW]; bool any3 = false;
                            for (uint w = 0; w < curW; w++) { q[w] = abc[w] & inRow[r3][w]; nq[w] = ~q[w]; any3 |= (q[w] != 0ul); }
                            if (!any3) continue;
                            for (uint w = 0; w < curW; w++) {
                                for (ulong bits = q[w]; bits; bits &= bits - 1ul) {
                                    uint ii = (w << 6) + uint(ctz(bits));
                                    for (uint k = 0; k < curW; k++) adj[ii * MW + k] &= nq[k];
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    ulong stkCand[8][MW];
    uchar stkMaxW[8];
    uchar stkLeft[8];
    uchar stkSlots[8];
    int sp = 0;
    for (uint w = 0; w < MW; w++) stkCand[0][w] = allM[w];
    stkMaxW[0] = uchar(curW - 1u);
    stkLeft[0] = NEED;
    stkSlots[0] = SLOTS;
    while (sp >= 0) {
        int mw = int(stkMaxW[sp]);
        int left = int(stkLeft[sp]);
        int slots = int(stkSlots[sp]);
        if (slots == 0) { sp--; continue; }
        int foundW = -1;
        for (int w = mw; w >= 0; w--) {
            if (stkCand[sp][w] != 0ul) { foundW = w; break; }
        }
        if (foundW < 0) { sp--; continue; }
        int b = 63 - clz(stkCand[sp][foundW]);
        int i = (foundW << 6) + b;
        int g = int(gains[i]);
        if (g * slots < left) { sp--; continue; }
        if (g >= left) return true;
        ulong prevW = stkCand[sp][foundW];
        stkCand[sp][foundW] = prevW ^ (1ul << b);
        stkMaxW[sp] = uchar(foundW);
        if (slots == 1) continue;
        int nsp = sp + 1;
        int ncand = 0;
        ulong maskHi = (b == 63) ? ~0ul : ((1ul << (b + 1)) - 1ul);
        device const ulong* rowAdj = adj + uint(i) * MW;
        for (int k = 0; k < foundW; k++) {
            ulong v = stkCand[sp][k] & rowAdj[k];
            stkCand[nsp][k] = v;
            ncand += int(popcount(v));
        }
        ulong vw = prevW & maskHi & rowAdj[foundW];
        stkCand[nsp][foundW] = vw;
        ncand += int(popcount(vw));
        if (ncand == 0) continue;
        if (g * (slots - 1) < left - g || (g == 1 && ncand < left - 1)) continue;
        stkMaxW[nsp] = uchar(foundW);
        stkLeft[nsp] = uchar(left - g);
        stkSlots[nsp] = uchar(slots - 1);
        sp = nsp;
    }
    return false;
}

kernel void packCores11(device const ushort* cores [[buffer(0)]],
                        device uint* optBuf [[buffer(1)]],
                        device const ushort* optCnt [[buffer(2)]],
                        device ulong* adjBuf [[buffer(3)]],
                        device uchar* out [[buffer(4)]],
                        device const uint* params [[buffer(5)]],
                        uint gid [[thread_position_in_grid]]) {
    uint N = params[0];
    if (gid >= N) return;
    if (out[gid] != 3) return;
    uint nOpt = optCnt[gid];
    uint cols[11];
    for (uint j = 0; j < 11; j++) cols[j] = 0;
    uint base = gid * 17;
    for (uint i = 0; i < 17; i++) {
        uint r = cores[base + i];
        for (uint j = 0; j < 11; j++) cols[j] |= ((r >> j) & 1u) << i;
    }
    device uint* opt = optBuf + size_t(gid) * MAX_OPT;
    for (uint a = 1; a < nOpt; a++) {
        uint v = opt[a];
        uint pv = popcount(v);
        int b = int(a) - 1;
        while (b >= 0 && popcount(opt[b]) > pv) { opt[b + 1] = opt[b]; b--; }
        opt[b + 1] = v;
    }
    if (nOpt <= 64u) {
        out[gid] = checkPack64(opt, nOpt, cols) ? 1 : 0;
    } else {
        out[gid] = checkPack256(opt, adjBuf + size_t(gid) * MAX_OPT * MW, nOpt, cols) ? 1 : 0;
    }
}
