"""Expand symmetry-reduced logs. Compare with a full log."""
from collections import Counter
from pathlib import Path
import argparse

arg = argparse.ArgumentParser()
arg.add_argument('maps', type=Path)
arg.add_argument('logs', type=Path, nargs='+')
arg.add_argument('--compare', type=Path)
opt = arg.parse_args()
A = ''.join(Path('problems/benchmarks/z18_4_196.txt').read_text().split())
base = frozenset(i for i, c in enumerate(A) if c == '1')
maps = []
for line in opt.maps.read_text().splitlines():
    t, *p = map(int, line.split())
    a, b = p[:18], p[18:]
    assert sorted(a) == sorted(b) == list(range(18))
    perm = [18*j+i if t else 18*i+j for i in a for j in b]
    assert frozenset(perm[i] for i in base) == base
    maps.append(perm)
assert maps

def read(path):
    for line in path.read_text().splitlines():
        d, z = [frozenset(map(int, x.split())) for x in line.split('|')]
        assert d <= base and z.isdisjoint(base)
        yield d, z

result = {}
todo = [pair for log in opt.logs for pair in read(log)]
while todo:
    d, z = todo.pop()
    if d in result:
        assert result[d] == z
        continue
    result[d] = z
    for perm in maps:
        todo.append((frozenset(perm[i] for i in d), frozenset(perm[i] for i in z)))
print('expanded', sorted(Counter(map(len, result.values())).items()))
if opt.compare:
    assert result == dict(read(opt.compare))
    print('exact match')
