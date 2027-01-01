"""Exact check: for arbitrary scoring functions the signed line statistics
sum to zero over all rows and columns of any 0/1 matrix (any scores q, t, A)."""
from fractions import Fraction as Q
from itertools import combinations
import random, re
def lines(M):
    n = len(M)
    for A in (M, [list(c) for c in zip(*M)]):
        R = [frozenset(j for j in range(n) if r[j]) for r in A]
        C = [frozenset(i for i in range(n) if A[i][j]) for j in range(n)]
        for i in range(n): yield i, R, C
def total(M, q, t, a):
    s = Q(0)
    for i, R, C in lines(M):
        d, N = len(R[i]), sorted(R[i]); oth = [r for r in range(len(R)) if r != i]
        s += sum(a[d, len(C[c])] - a[len(C[c]), d] for c in N)
        s += sum(q[d, k] for r in oth if (k := len(R[i] & R[r])))
        s -= sum(Q(q[len(C[c]), len(C[c] & C[e])], len(C[c] & C[e])) for c in N for e in N if c != e)
        s += Q(sum(t[k] for r, u in combinations(oth, 2) if (k := len(R[i] & R[r] & R[u]))), 3)
        s -= sum(Q(t[k := len(C[c] & C[e] & C[f])], k) for c, e, f in combinations(N, 3))
    return s
rnd = random.Random(1)
L = [re.sub(r'[^01]', '', l) for l in open('problems/benchmarks/z18_4_196.txt')]
W = [[int(x) for x in l] for l in L if len(l) == 18]
tests = [W] + [[[int(rnd.random() < p) for _ in range(18)] for _ in range(18)] for p in (.3, .6, .8)]
for M in tests:
    z = range(19)
    q = {(x, y): rnd.randint(-99, 99) for x in z for y in z}; a = {(x, y): rnd.randint(-99, 99) for x in z for y in z}
    t = {x: rnd.randint(-99, 99) for x in z}
    v = total(M, q, t, a); print(sum(map(sum, M)), 'ones: total', v); assert v == 0
