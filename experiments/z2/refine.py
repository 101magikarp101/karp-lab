"""Expand the class sizes left by classes.py (cut 7) into exact degree sequences and test them with profile.py's
linear program, then as an integer program. Usage: refine.py n m [seconds]. A survey, not a proof."""
import sys, time, importlib.util, os
from multiprocessing import Pool
import numpy as np
here = os.path.dirname(os.path.abspath(__file__))
def load(f):
    s = importlib.util.spec_from_file_location('z2' + f, f'{here}/{f}.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
P, C = load('profile'), load('classes')
from scipy.optimize import milp, LinearConstraint, Bounds
def both(a):
    if not P.feasible(a): return 0
    n, R, K = a; TR, TC, eq, beq, ub, bub = P.system(n, R, K); N = len(TR) + len(TC)
    s = milp(np.zeros(N), constraints=[LinearConstraint(P.mat(eq, N), beq, beq), LinearConstraint(P.mat(ub, N), -np.inf, bub)],
             integrality=np.ones(N), bounds=Bounds(0, np.inf), options={'time_limit': 10})
    return 1 if s.status == 2 else 2 if s.status == 0 else 3
def init(n, m): C.setup(n, m, [7])
def one(a):
    """Row sequence s against column class sizes y."""
    x, y, s = a; eq, beq, ub, bub = C.build(x, y); Z = np.zeros(len(C.T))
    more = [np.r_[(C.dg == d).astype(float), Z] for d in C.D]
    r = P.linprog(np.zeros(eq.shape[1]), A_ub=ub, b_ub=bub, A_eq=np.vstack([eq] + more), b_eq=beq + [s.get(d, 0) for d in C.D], method='highs')
    return r.status != 2
if __name__ == '__main__':
    n, m = int(sys.argv[1]), int(sys.argv[2]); lim = float(sys.argv[3]) if len(sys.argv) > 3 else 45; init(n, m); t = time.time()
    S = C.sizes(); left = [(a, b) for i, a in enumerate(S) for b in S[:i + 1] if C.test((a, b))]
    by = {}
    for s in P.seqs(n, m): by.setdefault(sum(k for d, k in s.items() if d >= 7), []).append(s)
    sides = sorted({q for x, y in left for q in ((x, y), (y, x))}); W = [(x, y, s) for x, y in sides for s in by.get(x[1], [])]
    ok = {q: [] for q in sides}
    with Pool(8, init, (n, m)) as pool:
        for w, f in zip(W, pool.imap(one, W, 32)):
            if f: ok[w[:2]].append(w[2])
            if time.time() - t > lim: print('  OUT OF TIME in the one-sided filter'); pool.terminate(); sys.exit()
        J = [(n, a, b) for x, y in left for i, a in enumerate(ok[x, y]) for j, b in enumerate(ok[y, x]) if x != y or j <= i]
        print(f'n={n} m={m}: {len(left)} size pairs, {len(W)} one-sided tests, {sum(map(len, ok.values()))} left, {len(J)} sequence pairs, {time.time()-t:.0f}s', flush=True)
        R = [0] * 4; keep = []; k = 0
        for a, r in zip(J, pool.imap(both, J, 4)):
            k += 1; R[r] += 1
            if r > 1: keep.append((r, a[1], a[2]))
            if time.time() - t > lim: pool.terminate(); break
    print(f'  tested {k}: LP excludes {R[0]}, integers {R[1]}, feasible {R[2]}, open {R[3]}, {time.time()-t:.0f}s')
    for x in keep[:12]: print('   ', x)
