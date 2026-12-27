"""Audit the six-deletion log using triples of *other* lines."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

A = Path('problems/benchmarks/z18_4_196.txt').read_text().split()
base = {18*i+j for i, row in enumerate(A) for j, b in enumerate(row) if b == '1'}
assert len(base) == 196
seen = set()
stats = Counter()
for line in Path(sys.argv[1]).read_text().splitlines():
    d, z = (frozenset(map(int, part.split())) for part in line.split('|'))
    assert len(d) == 6 and d <= base and d not in seen
    seen.add(d)
    assert len(z) in (7, 8) and z.isdisjoint(base)
    assert all(0 <= x < 324 for x in z)
    horizontal = len({x//18 for x in z}) == 1

    def position(x):
        r, c = divmod(x, 18)
        return (r, c) if horizontal else (c, r)

    r, = {position(x)[0] for x in z}
    rows = [0]*18
    for x in base-d:
        i, j = position(x)
        rows[i] |= 1 << j
    old = rows.pop(r)
    masks = {a & b & c for a, b, c in combinations(rows, 3)}
    masks = [m for m in masks if m.bit_count() >= 4]
    # Every new rectangle uses the modified line.
    def legal(s):
        row = old | sum(1 << position(x)[1] for x in s)
        return all((row & m).bit_count() < 4 for m in masks)

    assert all(legal([x]) for x in z)
    pairs = {frozenset(p) for p in combinations(z, 2) if not legal(p)}
    pair_bound = max(k for k in range(len(z)+1)
                     if any(all(not p.issubset(s) for p in pairs)
                            for s in combinations(z, k)))
    exact = max(k for k in range(pair_bound+1)
                if any(map(legal, combinations(z, k))))
    stats['row' if horizontal else 'column', len(z), pair_bound, exact] += 1
    assert exact <= 6
assert len(seen) == 420
for key, n in sorted(stats.items()):
    print(*key, n)
