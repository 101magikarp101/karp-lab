"""Degree-profile test for rectangle-free n x n matrices of weight m (z(n;2) upper bounds).
Usage: profile.py n m [seconds]   Floating-point LP: a survey, not a proof.
For each pair of degree sequences, a linear program over neighbourhood types:
a row type is (degree, number of neighbours of each column degree). Constraints:
type counts, edges between degree classes agree from both sides, a row meets at most n-1 others,
and the rows of two classes meet at most once per pair."""
import sys, itertools, time
from math import comb
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def seqs(n, m):
    """All {degree: count} with n lines, m ones and at most C(n,2) pairs."""
    cap = comb(n, 2); out = []
    q = m // n
    # cost above the supporting line of C(d,2) at q, q+1: c(d) = C(d,2) - q d + C(q+1,2) >= 0
    slack = cap - q * m + n * comb(q + 1, 2)
    cost = lambda d: comb(d, 2) - q * d + comb(q + 1, 2)
    ds = [d for d in range(0, n + 1) if d not in (q, q + 1) and cost(d) <= slack]
    def rec(i, left, lines, dev, cur):
        if i == len(ds):
            # x lines of degree q+1, the rest q
            x = m - dev - q * (n - lines)
            if 0 <= x <= n - lines:
                c = dict(cur); c[q + 1] = x; c[q] = n - lines - x
                out.append({d: k for d, k in sorted(c.items()) if k})
            return
        d = ds[i]; k = 0
        while k * cost(d) <= left and lines + k <= n:
            rec(i + 1, left - k * cost(d), lines + k, dev + k * d, cur + [(d, k)]); k += 1
    rec(0, slack, 0, 0, []); return out
def types(n, R, C):
    """(row degree, tuple of neighbour counts per column degree)"""
    cd = list(C); res = []
    for a in R:
        def rec(i, left, room, cur):
            if i == len(cd):
                if left == 0: res.append((a, tuple(cur)))
                return
            b = cd[i]
            for k in range(min(left, C[b]) + 1):
                if k * (b - 1) > room: break
                rec(i + 1, left - k, room - k * (b - 1), cur + [k])
        rec(0, a, n - 1, [])
    return res
def system(n, R, C):
    TR, TC = types(n, R, C), types(n, C, R); rd, cd = list(R), list(C); nr = len(TR)
    eq, beq, ub, bub = [], [], [], []
    for a in rd: eq.append({i: 1 for i, t in enumerate(TR) if t[0] == a}); beq.append(R[a])
    for b in cd: eq.append({nr + i: 1 for i, t in enumerate(TC) if t[0] == b}); beq.append(C[b])
    for ia, a in enumerate(rd):
        for ib, b in enumerate(cd):
            r = {i: t[1][ib] for i, t in enumerate(TR) if t[0] == a and t[1][ib]}
            for i, t in enumerate(TC):
                if t[0] == b and t[1][ia]: r[nr + i] = -t[1][ia]
            eq.append(r); beq.append(0)
    for ds, H, T, off in ((rd, R, TC, nr), (cd, C, TR, 0)):
        for i, a in enumerate(ds):
            for j in range(i + 1):
                ub.append({off + k: v for k, t in enumerate(T) if (v := comb(t[1][i], 2) if i == j else t[1][i] * t[1][j])})
                bub.append(comb(H[a], 2) if i == j else H[a] * H[ds[j]])
    return TR, TC, eq, beq, ub, bub
def mat(rows, N):
    r = [i for i, x in enumerate(rows) for _ in x]; c = [k for x in rows for k in x]; v = [y for x in rows for y in x.values()]
    return coo_matrix((v, (r, c)), shape=(len(rows), N)).tocsr()
def feasible(a):
    n, R, C = a; TR, TC, eq, beq, ub, bub = system(n, R, C); N = len(TR) + len(TC)
    if any(not e and b for e, b in zip(eq, beq)): return False
    s = linprog(np.zeros(N), A_ub=mat(ub, N), b_ub=bub, A_eq=mat(eq, N), b_eq=beq, method='highs')
    return s.status != 2
if __name__ == '__main__':
    n, m = int(sys.argv[1]), int(sys.argv[2]); lim = float(sys.argv[3]) if len(sys.argv) > 3 else 50
    S = seqs(n, m); P = [(n, R, C) for i, R in enumerate(S) for C in S[:i + 1]]; t = time.time(); left = []; done = 0
    print(f'n={n} m={m}: {len(S)} sequences, {len(P)} pairs', flush=True)
    with Pool(8) as pool:
        for p, f in zip(P, pool.imap(feasible, P, 16)):
            done += 1
            if f: left.append(p)
            if time.time() - t > lim: pool.terminate(); break
    print(f'  tested {done} of {len(P)}, not excluded {len(left)}, {time.time()-t:.0f}s')
    for _, R, C in left[:6]: print('   ', R, C)
