"""Class test for rectangle-free n x n matrices of weight m (upper bounds for z(n;2)).
Usage: classes.py n m CUTS [seconds]   e.g. classes.py 39 253 7   or   classes.py 39 253 6,7
Lines are split into classes by degree at the cuts. For each choice of class sizes on both sides a linear
program over line types (degree, neighbours per opposite class) tests: sizes, total weight, edges between
classes, at most one meeting per pair of lines. Floating point: a survey, not a proof."""
import sys, time
from math import comb
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog
def setup(n_, m_, cuts_, intg_=0):
    global n, m, lo, hi, K, q, slack, cost, D, T, cls, dg, U, A_pairs, intg
    n, m, intg = n_, m_, intg_; q = m // n
    slack = comb(n, 2) - q * m + n * comb(q + 1, 2); cost = lambda d: comb(d, 2) - q * d + comb(q + 1, 2)
    D = [d for d in range(0, n + 1) if cost(d) <= slack]
    cuts = [0] + cuts_ ; lo = cuts; hi = [c - 1 for c in cuts_] + [D[-1]]; K = len(lo); T = []
    for d in D:
        c = max(i for i in range(K) if lo[i] <= d)
        def rec(i, left, room, cur):
            if i == K:
                if left == 0: T.append((c, d, tuple(cur)))
                return
            for u in range(left + 1):
                if u * max(lo[i] - 1, 0) > room: break
                rec(i + 1, left - u, room - u * max(lo[i] - 1, 0), cur + [u])
        rec(0, d, n - 1, [])
    cls = np.array([t[0] for t in T]); dg = np.array([t[1] for t in T]); U = np.array([t[2] for t in T])
    A_pairs = []
    for i in range(K):
        for j in range(i + 1): A_pairs.append((i, j, U[:, i] * (U[:, i] - 1) // 2 if i == j else U[:, i] * U[:, j]))
def sizes():
    """Class sizes that a degree sequence can have."""
    out = []
    def rec(i, left, cur):
        if i == K - 1:
            s = cur + [left]
            # cheapest: minimise sum C(d,2) with class limits: LP over degrees is exact enough by convexity
            a = sum(x * lo[j] for j, x in enumerate(s)); b = sum(x * hi[j] for j, x in enumerate(s))
            if not a <= m <= b: return
            c = [lo[j] for j, x in enumerate(s) for _ in range(x)]; h = [hi[j] for j, x in enumerate(s) for _ in range(x)]
            need = m - sum(c)
            v = 0
            while need:
                av = [t for t in range(n) if c[t] < h[t] and c[t] <= v]
                for t in av[:need]: c[t] += 1
                need -= min(need, len(av)); v += 1 if not av or all(c[t] > v or c[t] == h[t] for t in range(n)) else 0
            if sum(comb(x, 2) for x in c) <= comb(n, 2): out.append(tuple(s))
            return
        for x in range(left + 1): rec(i + 1, left - x, cur + [x])
    rec(0, n, []); return out
def build(R, C):
    N = len(T); eq = []; beq = []; ub = []; bub = []; Z = np.zeros(N)
    for c in range(K):
        e = (cls == c).astype(float); eq += [np.r_[e, Z], np.r_[Z, e]]; beq += [R[c], C[c]]
    eq += [np.r_[dg, Z]]; beq += [m]
    for a in range(K):
        for b in range(K): eq.append(np.r_[U[:, b] * (cls == a), -U[:, a] * (cls == b)]); beq.append(0)
    for i, j, v in A_pairs:
        for H, side in ((C, 0), (R, 1)):
            ub.append(np.r_[v, Z] if side == 0 else np.r_[Z, v]); bub.append(comb(H[i], 2) if i == j else H[i] * H[j])
    return np.array(eq, float), beq, np.array(ub, float), bub
def test(p):
    eq, beq, ub, bub = build(*p)
    s = linprog(np.zeros(eq.shape[1]), A_ub=ub, b_ub=bub, A_eq=eq, b_eq=beq, method='highs')
    return s.status != 2
if __name__ == '__main__':
    a = (int(sys.argv[1]), int(sys.argv[2]), list(map(int, sys.argv[3].split(',')))); setup(*a)
    lim = float(sys.argv[4]) if len(sys.argv) > 4 else 40
    S = sizes(); P = [(R, C) for i, R in enumerate(S) for C in S[:i + 1]]; t = time.time(); left = []; k = 0
    with Pool(8, setup, a) as pool:
        for p, f in zip(P, pool.imap(test, P, 8)):
            k += 1
            if f: left.append(p)
            if time.time() - t > lim: pool.terminate(); break
    print(f'n={n} m={m} cuts {sys.argv[3]}: types {len(T)}, sizes {len(S)}, pairs {len(P)}, tested {k}, left {len(left)}, {time.time()-t:.0f}s', left[:3] + left[-2:])
