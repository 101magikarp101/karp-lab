"""Group corner matrices by independent permutations of rows and columns."""
import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path


def transpose(rows):
    return tuple(sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(10))


def signature(rows):
    def counts(lines):
        sizes = tuple(sorted(m.bit_count() for m in lines))
        pairs = tuple(sorted((min(a.bit_count(), b.bit_count()),
                              max(a.bit_count(), b.bit_count()), (a & b).bit_count())
                             for a, b in combinations(lines, 2)))
        return sizes, pairs
    return counts(rows), counts(transpose(rows))


def relabel(a, b):
    da = [x.bit_count() for x in a]
    db = [x.bit_count() for x in b]
    if sorted(da) != sorted(db):
        return None
    if sorted(sum(r >> j & 1 for r in a) for j in range(10)) != sorted(
        sum(r >> j & 1 for r in b) for j in range(10)
    ):
        return None

    def vertex_profiles(rows):
        cols = [m.bit_count() for m in transpose(rows)]
        return [tuple(sorted(cols[j] for j in range(10) if r >> j & 1)) for r in rows]

    profiles_a = vertex_profiles(a)
    profiles_b = vertex_profiles(b)

    def match(p, left, right, used):
        if len(p) == 10:
            order_a = sorted(range(10), key=left.__getitem__)
            order_b = sorted(range(10), key=right.__getitem__)
            column = [0] * 10
            for i, j in zip(order_a, order_b):
                column[i] = j
            return p, column
        i = len(p)
        next_a = [2 * prefix + ((a[i] >> j) & 1) for j, prefix in enumerate(left)]
        sorted_a = sorted(next_a)
        for k in range(10):
            if used >> k & 1 or profiles_a[i] != profiles_b[k]:
                continue
            next_b = [2 * prefix + ((b[k] >> j) & 1) for j, prefix in enumerate(right)]
            if sorted_a == sorted(next_b):
                result = match(p + [k], next_a, next_b, used | 1 << k)
                if result is not None:
                    return result
        return None

    return match([], [0] * 10, [0] * 10, 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corners", type=Path)
    parser.add_argument("maps", type=Path)
    args = parser.parse_args()
    reps = []
    by_signature = defaultdict(list)
    with args.maps.open("w") as output:
        for i, line in enumerate(args.corners.read_text().splitlines()):
            r = tuple(map(int, line.split()))
            if len(r) != 10 or any(not 0 <= m < 1024 for m in r):
                raise ValueError("invalid corner")
            key = signature(r)
            for j in by_signature[key]:
                rep = reps[j]
                result = relabel(rep, r)
                if result is not None:
                    rp, cp = result
                    if any((rep[u] >> v & 1) != (r[rp[u]] >> cp[v] & 1)
                           for u in range(10) for v in range(10)):
                        raise ValueError("invalid map")
                    print(i, j, *rp, *cp, file=output)
                    break
            else:
                print(*r)
                print(i, len(reps), *range(10), *range(10), file=output)
                by_signature[key].append(len(reps))
                reps.append(r)


if __name__ == "__main__":
    main()
