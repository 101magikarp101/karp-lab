"""Integer weights for excluding weight 181 on 17x17, mirroring `Karp.scan` in Lean.
Usage: lp17.py make SCALE > weights-181.json | lp17.py check weights-181.json | lp17.py lean weights-181.json > Weights181.lean"""
import sys, json
N, W, LO, HI = 17, 181, 0, 17
CAP = {1: 16, 2: 32, 3: 48, 4: 50, 5: 58, 6: 67, 7: 77, 8: 86, 9: 92}
def cap(d, k):
    if k == 0: return 0
    if k <= 9: return CAP[k] + k
    if k == 10: return 108 if d <= 10 else 110
    if k == 11: return 116 if d <= 11 else 117
    return N * k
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
        r[len(idx)] = d - W / N; r[n] = -1
        return r
    def worst(x, d):
        g = lambda c: 0 if c == d else (x[idx[d, c]] if c > d else -x[idx[c, d]])
        cur = {(0, 0): (0.0, ())}
        for c in range(HI, LO - 1, -1):
            gc = g(c); new = dict(cur)
            for k in range(d):
                for (kk, s) in [q for q in new if q[0] == k]:
                    v, l = new[kk, s]
                    if s + c > cap(d, k + 1): continue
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
            if w[0] + x[len(idx)] * (d - W / N) < x[n] - 1e-7 or it == 0:
                if (d, w[1]) not in seen: seen.add((d, w[1])); A.append(row(d, w[1])); add += 1
        if not add: break
        r = linprog(np.r_[np.zeros(n), -1.0], A_ub=-np.array(A), b_ub=np.zeros(len(A)), bounds=[(-box, box)] * n + [(None, 1.0)], method='highs'); x = r.x
        if x[n] < 1e-7: sys.exit('infeasible')
    return x, idx
def make(sc):
    x, idx = solve(); G = [[0] * (N + 1) for _ in range(N + 1)]
    for (a, b), i in idx.items(): G[a][b] = round(sc * x[i]); G[b][a] = -G[a][b]
    print('margin', x[-1], file=sys.stderr)
    json.dump(dict(W=W, G=G, mu=round(sc * x[-2])), sys.stdout)
def tables(D):
    G, m = D['G'], -D['mu']; off = max(0, -N * min(map(min, G))); g = [[N * v + off for v in r] for r in G]
    return g, [[min(r[:c + 1]) for c in range(N + 1)] for r in g], [[cap(d, k) for k in range(N + 1)] for d in range(N + 1)], off, m
def check(D):
    g, mn, cp, off, m = tables(D); steps = 0; deep = 0
    assert all(g[a][b] + g[b][a] == 2 * off for a in range(N + 1) for b in range(N + 1)) and m >= 0
    for d in range(N + 1):
        goal = (off + N * m) * d; st = [(N, d, 0, m * W, 0)]
        while st:
            c, r, s, v, f = st.pop(); steps += 1; deep = max(deep, f)
            if goal < v + r * mn[d][c]: continue
            if r == 0: sys.exit(f'fails at d={d} load {s}')
            if s + c <= cp[d][d - r + 1]: st.append((c, r - 1, s + c, v + g[d][c], f + 1))
            if c: st.append((c - 1, r, s, v, f + 1))
    print('ok: steps', steps, 'depth', deep, 'offset', off, 'm', m)
def lean(D):
    g, mn, cp, off, m = tables(D); fmt = lambda t: '[' + ',\n  '.join('[' + ','.join(map(str, r)) + ']' for r in t) + ']'
    print(f'/-! Weights for excluding weight {W} on 17x17. -/')
    print(f'namespace Karp.W{W}\ndef off : Nat := {off}\ndef m : Nat := {m}')
    for n, t in (('g', g), ('mn', mn), ('cap', cp)): print(f'def {n} : List (List Nat) := {fmt(t)}')
    print(f'end Karp.W{W}')
if sys.argv[1] == 'make': make(int(sys.argv[2]))
elif sys.argv[1] == 'check': check(json.load(open(sys.argv[2])))
else: lean(json.load(open(sys.argv[2])))
