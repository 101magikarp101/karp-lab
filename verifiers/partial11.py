"""Cross-check partial developments using forbidden shifts and clique bounds."""

import csv
from itertools import combinations
from math import gcd
import sys

N = 207
ALL = (1 << N) - 1
POWERS = [pow(55, i, N) for i in range(11)]


def candidates(scaled, occupied):
    # A translated mark x+t is acceptable for exactly the shifts in ok[x].
    free = ALL ^ sum(1 << x for x in occupied)
    doubled = free | (free << N)
    ok = [(doubled >> i) & ALL for i in range(N)]
    for row in scaled:
        shifts = ALL
        for x in row:
            shifts &= ok[x]
            if not shifts:
                break
        while shifts:
            t = (shifts & -shifts).bit_length() - 1
            shifts &= shifts - 1
            yield [(t+x) % N for x in row]


def maximum(rows):
    # Vertex sets are Python bigints. Colour the disjointness graph greedily
    # at each node. A clique uses at most one vertex per colour.
    incident = [0] * N
    for i, row in enumerate(rows):
        for x in row:
            incident[x] |= 1 << i
    adj = []
    vertices = (1 << len(rows)) - 1
    for row in rows:
        neighbors = vertices
        for x in row:
            neighbors &= ~incident[x]
        adj.append(neighbors)

    def expand(pool, size, best):
        order = []
        remaining = pool
        colours = 0
        while remaining:
            choices = remaining
            colours += 1
            while choices:
                v = choices & -choices
                i = v.bit_length() - 1
                choices ^= v
                choices &= ~adj[i]
                remaining ^= v
                order.append((i, colours))
        for i, bound in reversed(order):
            if size + bound <= best:
                break
            best = expand(pool & adj[i], size + 1, best)
            pool ^= 1 << i
        return max(best, size)

    return expand(vertices, 0, 0)


def main(path):
    with open(path) as f:
        data = [tuple(map(int, r)) for r in list(csv.reader(f, delimiter="\t"))[1:]]
    table = {(b, t, m): (n, k) for b, t, m, n, k in data}
    bases = [list(map(int, line.split())) for line in sys.stdin]
    scaled = [[x*u % N for x in row] for row in bases
              for u in range(1, N) if gcd(u, N) == 1]
    checked = 0
    for b, row in enumerate(bases):
        for t in range(23):
            images = [{(x+t)*u % N for x in row} for u in POWERS]
            if any(images[0] & r for r in images[1:]):
                continue
            for count in range(4):
                unseen = set(combinations(range(11), count))
                while unseen:
                    seed = min(unseen)
                    shifts = {tuple(sorted((i+j) % 11 for i in seed)) for j in range(11)}
                    unseen -= shifts
                    mask = min(sum(1 << i for i in s) for s in shifts)
                    occupied = set().union(*(r for i, r in enumerate(images) if i not in seed))
                    rows = list(candidates(scaled, occupied))
                    result = len(rows), maximum(rows)
                    if table.pop((b, t, mask)) != result or result[1] >= count+4:
                        raise ValueError((b, t, mask, result))
                    checked += 1
    if table or checked != len(data) or checked != 88:
        raise ValueError("case count mismatch")
    print(f"PASS {checked} partial developments")


if __name__ == "__main__":
    main(sys.argv[1])
