"""Enumerate degree-11 blocks and the incident strips for k=7."""
from itertools import combinations_with_replacement, permutations, product


def permute_columns(rows, order):
    return tuple(sorted(sum(((r >> j) & 1) << i for i, j in enumerate(order))
                        for r in rows))


def column_degrees(rows):
    return tuple(sum((r >> j) & 1 for r in rows) for j in range(4))


def main():
    orderings = tuple(permutations(range(4)))
    odd = [r for r in range(16) if r.bit_count() % 2]
    cores = set()
    for rows in product(odd, repeat=4):
        cols = column_degrees(rows)
        if any(d not in (1, 3) for d in cols):
            continue
        if sum(cols) not in (6, 10):
            continue
        cores.add(min(permute_columns(rows, p) for p in orderings))
    if len(cores) != 4:
        raise SystemExit("unexpected number of cores")
    for rows in sorted(cores, key=lambda r: (sum(x.bit_count() for x in r), r)):
        weight = sum(r.bit_count() for r in rows)
        counts = []
        for degrees in (column_degrees(rows), tuple(r.bit_count() for r in rows)):
            target = tuple((11 - d) // 2 for d in degrees)
            count = sum(column_degrees(strip) == target
                        for strip in combinations_with_replacement(odd, 7))
            if count != (4 if weight == 6 else 10):
                raise SystemExit("unexpected strip count")
            counts.append(count)
        print(weight, rows, *counts)


if __name__ == "__main__":
    main()
