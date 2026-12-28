"""Replay both rectangular searches and check exact certificates and arithmetic."""
from itertools import combinations
from math import comb
from subprocess import check_output
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

# Least significant bit first. These are rectangular K(3,4)-free matrices.
examples = {
    (17, 12, 120): [2303,3871,871,889,1451,1461,1741,1747,940,946,3018,3028,3436,3442,1478,3750,3768],
    (17, 9, 96): [127,159,231,249,427,430,437,461,467,470,188,301,307,310,331,334,341],
    (17, 10, 105): [127,415,487,505,683,686,693,717,723,726,813,819,822,843,846,853,188],
    (15, 11, 100): [255,1823,2019,877,950,1402,1742,1721,725,1333,1481,1652,984,1452,1872],
    (16, 11, 106): [255,1823,2019,877,950,1402,1742,441,725,1333,1625,1701,1481,984,1452,1652],
    (17, 11, 112): [255,1823,871,953,1402,1710,1485,1747,876,946,1393,970,1641,1443,1701,1478,1752],
}


def verify(m, b, w, rows):
    assert len(rows) == m and all(0 <= x < 1 << b for x in rows)
    assert sum(x.bit_count() for x in rows) == w
    assert all((x & y & z).bit_count() < 4 for x, y, z in combinations(rows, 3))
    columns = [sum((x >> j & 1) << i for i, x in enumerate(rows)) for j in range(b)]
    assert all((a & c & d & e).bit_count() < 3 for a,c,d,e in combinations(columns, 4))


def run(exe, *args):
    result = check_output([exe, *map(str, args)], text=True).strip()
    print(exe, args, result, flush=True)
    return result.split(' |')[0]


for key, rows in examples.items():
    verify(*key, rows)
for exe in sys.argv[1:] or ['build/rect', 'build/rect2']:
    for m, b, w in [(17,9,96), (17,10,105), (15,11,100)]:
        # The 105 control can be slow from scratch. Its saved witness
        # is checked above. Use the other two for positive search tests.
        if b == 10:
            assert run(exe, m, b, w+1) == 'excluded'
            continue
        answer = run(exe, m, b, w).split()
        assert answer.pop() == 'found'
        verify(m, b, w, list(map(int, answer)))
        assert run(exe, m, b, w+1) == 'excluded'
    assert run(exe, 'lift') == 'excluded'

# Direct dynamic programming over small row degrees with four-set capacity.
L = []
for d in range(9):
    cost = {0: 0}
    for _ in range(17):
        nxt = {}
        for w, c in cost.items():
            for r in range(d+1):
                nxt[w+r] = min(nxt.get(w+r, 10**6), c+comb(r, 4))
        cost = nxt
    L.append(max(w for w,c in cost.items() if c <= 2*comb(d, 4)))
assert 100*16//15 == 106 and 106*17//16 == 112 and 106*12//11 == 115
assert 114*17//16 == 121
L.extend([96,105,112,121])
for d in range(13,19):
    L.append(L[-1]*d//(d-1))
assert all(d*(d-1)-v >= 13*d-145 for d,v in enumerate(L))
assert 18*145//13 == 200
print('PASS', L, 'upper 200')
