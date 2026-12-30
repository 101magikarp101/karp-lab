"""Reduce the width-ten replay to explicit row/column permutation images.

No completeness property of the labelling heuristic is required. Ties may
leave redundant images. Every merge uses exact equality after relabelling.
"""
import argparse
from collections import defaultdict
from itertools import combinations, permutations, product
from math import factorial, prod
from pathlib import Path

CERT = Path("experiments/z18/load103-lean.txt")


def image(rows):
    if (len(rows) != 17 or not all(0 <= r < 1024 for r in rows)
            or sum(r.bit_count() for r in rows) != 103
            or max(r.bit_count() for r in rows) != 7
            or any((x & y & z).bit_count() >= 4 for x, y, z in combinations(rows, 3))):
        raise ValueError("invalid width-ten core")
    cols = [sum(((r >> i) & 1) << j for j, r in enumerate(rows)) for i in range(10)]
    groups = defaultdict(list)
    for i, a in enumerate(cols):
        key = tuple(sorted(((a & b).bit_count(), b.bit_count()) for b in cols))
        groups[key].append(i)
    blocks = [groups[k] for k in sorted(groups)]
    if prod(factorial(len(b)) for b in blocks) > 720:
        blocks = [[i] for b in blocks for i in b]

    def relabel(parts):
        order = sum(parts, ())
        assert sorted(order) == list(range(10))
        masks = [1 << i for i in order]
        return tuple(sorted(sum(1 << j for j, bit in enumerate(masks) if r & bit)
                            for r in rows))

    return min(relabel(parts) for parts in product(*map(permutations, blocks)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cores", type=Path)
    p.add_argument("--write", action="store_true")
    opt = p.parse_args()
    lines = opt.cores.read_text().splitlines()
    reps = sorted({image(tuple(map(int, l.split()))) for l in lines})
    print(len(lines), "raw;", len(reps), "images")
    if len(lines) != 41999:
        raise ValueError("incomplete or unexpected enumeration")
    data = "".join(" ".join(map(str, r)) + "\n" for r in reps)
    if opt.write:
        CERT.write_text(data)
    elif data != CERT.read_text():
        raise ValueError("representative set differs from Lean inputs")


if __name__ == "__main__":
    main()
