"""Independent exact graph test. Use --partial for the deleted-row experiment."""
import gzip
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

import numpy as np

HERE = Path(__file__).parent
ALL = (1 << 131072) - 1
MASKS = [ALL // (1 + (1 << (1 << j))) for j in range(17)]
FOUR = ALL ^ sum(1 << i for i in range(131072) if i.bit_count() < 4)
LARGE = sum(1 << i for i in range(131072) if i.bit_count() >= 11)


def up(x):
    x &= FOUR
    for j, b in enumerate(MASKS):
        x |= (x & b) << (1 << j)
    return x


def bits(x):
    while x:
        y = x & -x
        yield y.bit_length() - 1
        x -= y


def graph(k, target, rows):
    # Bit i of b says all rows in subset i occur in this core column.
    a = p = t = 0
    for col in range(k):
        b = ALL
        for i, r in enumerate(rows):
            if not (r >> col & 1):
                b &= MASKS[i]
        t |= p & b
        p |= a & b
        a |= b
    supports = sorted(bits(LARGE & ~up(t)), key=int.bit_count, reverse=True)
    req = target - k - sum(x.bit_count() for x in rows) - 10 * (18 - k)
    y = np.asarray(supports, dtype=np.uint32)
    tab = np.unpackbits(np.frombuffer((ALL ^ up(p)).to_bytes(16384, 'little'),
                                      dtype='u1'), bitorder='little')
    matrix = tab[y[:, None] & y[None, :]]
    if np.any(matrix.diagonal()):
        return -1  # Inconclusive if duplicates are possible.
    adj = [int.from_bytes(r, 'little')
           for r in np.packbits(matrix, axis=1, bitorder='little')]
    wt = [x.bit_count() - 10 for x in supports]

    def go(pool, need, slots):
        if need <= 0:
            return True
        if not slots:
            return False
        while pool:
            rest = pool
            bound = 0
            for _ in range(slots):
                if not rest or bound >= need:
                    break
                bound += wt[(rest & -rest).bit_length() - 1]
                color = rest
                while color:
                    bit = color & -color
                    rest ^= bit
                    color ^= bit
                    color &= ~adj[bit.bit_length() - 1]
            if bound < need:
                return False
            bit = pool & -pool
            i = bit.bit_length() - 1
            pool ^= bit
            if go(pool & adj[i], need - wt[i], slots - 1):
                return True
        return False

    return int(go((1 << len(supports)) - 1, req, 18 - k))


def cases(name):
    with gzip.open(HERE / name, 'rt') as f:
        for line in f:
            k, e, *rows = map(int, line.split())
            assert len(rows) == 17 and 0 <= min(rows) <= max(rows) < (1 << k)
            assert all((a & b & c).bit_count() <= 3
                       for a, b, c in combinations(rows, 3))
            yield k, e, rows, sum(x.bit_count() for x in rows)


def partial():
    for j in (1, 2, 3):
        for t in (0, 1, 2):
            counts = Counter()
            for i, (k, e, rows, w) in enumerate(cases('cores.gz')):
                if i % 80 >= 6 or w not in (110, 102, 118):
                    continue
                rows.sort(key=int.bit_count)
                target = e - sum(x.bit_count() for x in rows[:j]) + t*j
                b = graph(k, target, rows[j:] + [0]*j)
                counts[k, w, b] += 1
            print(j, t, counts, flush=True)


if __name__ == '__main__':
    if '--partial' in sys.argv:
        partial()
    else:
        for name, expected in [('control.gz', 1), ('cores.gz', 0)]:
            counts = Counter()
            for k, e, rows, w in cases(name):
                assert graph(k, e, rows) == expected
                counts[k, w] += 1
            print(name, sum(counts.values()), counts, flush=True)
