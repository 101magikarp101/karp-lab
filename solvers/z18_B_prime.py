"""Bound prime-order actions. Emit remaining C5 quotients to stdout."""
from itertools import combinations_with_replacement, product
from math import comb
import sys


def fixed_bound(f, g):
    # Balance column degrees to minimize the sum of binomial coefficients.
    return max(w for w in range(f*g+1)
               if sum(comb((w+i)//g, 4) for i in range(g)) <= 3*comb(f, 4))


def cap(row, p, g):
    # Maximum number of fixed columns incident to this moving row orbit.
    d = comb(p, 4)
    used = p*sum(comb(k, 4) for k in row)
    return min(g, 3 - (used+d-1)//d)


def small(p, m, n):
    f, g = 18-p*m, 18-p*n
    fixed = min(fixed_bound(f, g), fixed_bound(g, f))
    best = 0
    for flat in product(range(p+1), repeat=m*n):
        rows = [flat[i*n:(i+1)*n] for i in range(m)]
        cols = list(zip(*rows)) if rows else [()]*n
        caps = [cap(r, p, g) for r in rows] + [cap(c, p, f) for c in cols]
        if min(caps) < 0:
            continue
        bound = p*(sum(flat)+sum(caps))+fixed
        if bound >= 197:
            assert (p, flat, caps) == (17, (10,), [1, 1])
            # See queue/z18-B.md for the triple-count obstruction.
        best = max(best, bound)
    print(p, m, n, best, file=sys.stderr)


for p in (5, 7, 11, 13, 17):
    for n in range(1, 18//p+1):
        for m in range(n+1):
            if (m, n) != (3, 3):
                small(p, m, n)

# A mask describes the moving row orbits meeting one fixed column.
options = []
for masks in combinations_with_replacement(range(8), 3):
    common = [sum(i & s == s for i in masks) for s in range(8)]
    options.append((sum(i.bit_count() for i in masks), masks, common))


def strips(rows):
    limits = {}
    for a, b, d in product(range(5), repeat=3):
        if a+b+d != 4:
            continue
        den = comb(5, a)*comb(5, b)*comb(5, d)
        num = 5*sum(comb(i, a)*comb(j, b)*comb(k, d) for i, j, k in zip(*rows))
        h = 3 - (num+den-1)//den
        if h < 0:
            return []
        s = (a > 0) + 2*(b > 0) + 4*(d > 0)
        limits[s] = min(limits.get(s, 3), h)
    return [(w, t) for w, t, common in options
            if all(common[s] <= h for s, h in limits.items())]


possible = [r for r in product(range(6), repeat=3) if cap(r, 5, 3) >= 0]
for rows in combinations_with_replacement(possible, 3):
    cols = tuple(zip(*rows))
    if cols != tuple(sorted(cols)) or min(cap(c, 5, 3) for c in cols) < 0:
        continue
    base = sum(map(sum, rows))
    if base + sum(cap(r, 5, 3) for r in rows+cols) < 38:
        continue
    for (w, x), (v, y) in product(strips(rows), strips(cols)):
        need = max(0, 197-5*(base+w+v))
        if need <= 9:
            print(*sum(rows, ()), *x, *y, need)
