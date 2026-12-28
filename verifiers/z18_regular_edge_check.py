"""Independently exclude a 61- or 62-one corner by tracking column triples."""
from itertools import combinations
from math import comb

WIDTH = 10
FULL = (1 << WIDTH) - 1
MASKS = [[r for r in range(FULL + 1) if r.bit_count() == d] for d in range(11)]
TRIPLES = [0] * (FULL + 1)
for i, t in enumerate(combinations(range(WIDTH), 3)):
    triple = sum(1 << c for c in t)
    for row in range(FULL + 1):
        if row & triple == triple:
            TRIPLES[row] |= 1 << i


def sequences(left, weight, cap, budget):
    if left == 0:
        if not weight:
            yield ()
        return
    for d in range(min(cap, weight - 3 * (left - 1)), 2, -1):
        if weight <= left * d and comb(d, 3) <= budget:
            for tail in sequences(left - 1, weight - d, d, budget - comb(d, 3)):
                yield (d,) + tail


def feasible(rows, columns):
    def visit(depth, remaining, seen, twice, tied, previous):
        if depth == WIDTH:
            return not any(remaining)
        left = WIDTH - depth
        available = sum(1 << c for c, d in enumerate(remaining) if d)
        required = sum(1 << c for c, d in enumerate(remaining) if d == left)
        for row in MASKS[rows[depth]]:
            if row < previous or row & ~available or required & ~row:
                continue
            if row & tied & ~(row << 1):
                continue
            triples = TRIPLES[row]
            if triples & twice:
                continue
            save = tuple(d - ((row >> c) & 1) for c, d in enumerate(remaining))
            if max(save) >= left:
                continue
            same_degree = depth + 1 < WIDTH and rows[depth] == rows[depth + 1]
            if visit(depth + 1, save, seen | triples, twice | (seen & triples),
                     tied & ~(row ^ (row << 1)), row if same_degree else 0):
                return True
        return False

    tied = sum(1 << c for c in range(1, WIDTH) if columns[c] == columns[c - 1])
    return visit(0, columns, 0, 0, tied, 0)


if __name__ == "__main__":
    for weight in (61, 62):
        profiles = list(sequences(WIDTH, weight, WIDTH, 240))
        checked = 0
        for i, r in enumerate(profiles):
            for c in profiles[i:]:
                if feasible(r, c):
                    raise SystemExit(f"possible corner at {weight}: {r}, {c}")
                checked += 1
        print(f"PASS {weight}: {checked} profile pairs")
