"""Integer weights for excluding weight 199, and an exact check that mirrors `Karp.scanH` in Lean.
Usage: lp.py make SCALE > weights-199.json   |   lp.py check weights-199.json   |   lp.py lean weights-199.json > Weights199.lean
A line of degree d crosses lines of degrees c1 >= c2 >= ... and the loads of the k largest are capped:
k <= 9 by the older searches, k = 10 by 114 (115 when d >= 14), k = 11 by 121 when d = 11.
For d = 12, 13 the load of eleven may be 122, but only if c12 >= 11 (rule `hole`)."""
import sys, json
W, LO, HI = 199, 0, 18
CAP = {1: 17, 2: 34, 3: 51, 4: 53, 5: 61, 6: 71, 7: 81, 8: 90, 9: 97}
def cap(d, k):
    if k == 0: return 0
    if k <= 9: return CAP[k] + k
    if k == 10: return 114 if d <= 13 else 115
    if k == 11 and d <= 11: return 121
    if k == 11 and d <= 13: return 122
    return 18 * k
def hole(d, k, s, c):  # the k-th line has degree c, the k-1 before it have load s
    return 11 < d <= 13 and k == 12 and s == 122 and c <= 10
def solve(box=30.0):
    import numpy as np
    from scipy.optimize import linprog
    D = range(LO, HI + 1); idx = {}
    for a in D:
        for b in D:
            if a < b: idx[a, b] = len(idx)
    n = len(idx) + 1
    def row(d, cs):
        r = np.zeros(n + 1)
        for c in cs:
            if c > d: r[idx[d, c]] += 1
            elif c < d: r[idx[c, d]] -= 1
        r[len(idx)] = d - W / 18; r[n] = -1
        return r
    def worst(x, d):
        g = lambda c: 0 if c == d else (x[idx[d, c]] if c > d else -x[idx[c, d]])
        cur = {(0, 0): (0.0, ())}
        for c in range(HI, LO - 1, -1):
            gc = g(c); new = dict(cur)
            for k in range(d):
                for (kk, s) in [q for q in new if q[0] == k]:
                    v, l = new[kk, s]
                    if s + c > cap(d, k + 1) or hole(d, k + 1, s, c): continue
                    q = (k + 1, s + c); v2 = v + gc
                    if q not in new or v2 < new[q][0] - 1e-12: new[q] = (v2, l + (c,))
            cur = new
        return min(((v, l) for (k, s), (v, l) in cur.items() if k == d), default=None)
    x = np.zeros(n + 1); A = []; seen = set()
    for (a, b), i in idx.items(): x[i] = a - b
    x[len(idx)] = -12.5
    for it in range(600):
        add = 0
        for d in D:
            w = worst(x, d)
            if w is None: continue
            if w[0] + x[len(idx)] * (d - W / 18) < x[n] - 1e-7 or it == 0:
                if (d, w[1]) not in seen: seen.add((d, w[1])); A.append(row(d, w[1])); add += 1
        if not add: break
        r = linprog(np.r_[np.zeros(n), -1.0], A_ub=-np.array(A), b_ub=np.zeros(len(A)), bounds=[(-box, box)] * n + [(None, 1.0)], method='highs'); x = r.x
        if x[n] < 1e-7: sys.exit('infeasible')
    return x, idx
def make(sc):
    x, idx = solve(); G = [[0] * 19 for _ in range(19)]
    for (a, b), i in idx.items(): G[a][b] = round(sc * x[i]); G[b][a] = -G[a][b]
    print('margin', x[-1], file=sys.stderr)
    json.dump(dict(W=W, G=G, mu=round(sc * x[-2])), sys.stdout)
def tables(D):
    G, m = D['G'], -D['mu']; off = max(0, -18 * min(map(min, G))); g = [[18 * v + off for v in r] for r in G]
    return g, [[min(r[:c + 1]) for c in range(19)] for r in g], [[cap(d, k) for k in range(19)] for d in range(19)], off, m
def check(D):
    g, mn, cp, off, m = tables(D); steps = 0; deep = 0
    assert all(g[a][b] + g[b][a] == 2 * off for a in range(19) for b in range(19)) and m >= 0
    for d in range(19):
        goal = (off + 18 * m) * d; st = [(18, d, 0, m * W, 0)]
        while st:
            c, r, s, v, f = st.pop(); steps += 1; deep = max(deep, f)
            if goal < v + r * mn[d][c]: continue
            if r == 0: sys.exit(f'fails at d={d} load {s}')
            if s + c <= cp[d][d - r + 1] and not hole(d, d - r + 1, s, c): st.append((c, r - 1, s + c, v + g[d][c], f + 1))
            if c: st.append((c - 1, r, s, v, f + 1))
    print('ok: steps', steps, 'depth', deep, 'offset', off, 'm', m)
def lean(D):
    g, mn, cp, off, m = tables(D); fmt = lambda t: '[' + ',\n  '.join('[' + ','.join(map(str, r)) + ']' for r in t) + ']'
    print(f'/-! Weights for excluding weight {W}. Row degree `d`, column degree `c`:\n`g[d][c] = 18 G(d,c) + off` with G antisymmetric, `mn` its running minimum over `c`, and\n`cap[d][k]` the largest load of `k` lines that cross a line of degree `d`. -/')
    print(f'namespace Karp.W{W}\ndef off : Nat := {off}\ndef m : Nat := {m}')
    for n, t in (('g', g), ('mn', mn), ('cap', cp)): print(f'def {n} : List (List Nat) := {fmt(t)}')
    print(f'end Karp.W{W}')
if sys.argv[1] == 'make': make(int(sys.argv[2]))
elif sys.argv[1] == 'check': check(json.load(open(sys.argv[2])))
else: lean(json.load(open(sys.argv[2])))
