"""Generate wings at an edge joining two degree-twelve vertices."""
import argparse
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product

HEIGHT = 11
WIDTH = 6
ALL_ROWS = (1 << HEIGHT) - 1


@lru_cache(maxsize=8192)
def orbit_masks(groups, size):
    # Many prefixes induce the same partition of the row positions.
    if not groups:
        return (0,) if size == 0 else ()
    first, rest = groups[0], groups[1:]
    remaining = sum(group.bit_count() for group in rest)
    masks = []
    unused = first
    for count in range(min(size, first.bit_count()) + 1):
        if size - count <= remaining:
            chosen = first ^ unused
            masks.extend(chosen | continuation
                         for continuation in orbit_masks(rest, size - count))
        unused &= unused - 1
    return tuple(masks)


def generate(zero_sizes):
    def visit(chosen, groups):
        depth = len(chosen)
        if depth == WIDTH:
            yield tuple(ALL_ROWS ^ column for column in chosen)
            return
        degree = zero_sizes[depth]
        minimum = chosen[-1] if depth and zero_sizes[depth - 1] == degree else 0
        pair_unions = [a | b for a, b in combinations(chosen, 2)]
        for column in orbit_masks(groups, degree):
            if column < minimum or any((column | pair).bit_count() < 8 for pair in pair_unions):
                continue
            split = tuple(part for group in groups for part in (group & ~column, group & column) if part)
            yield from visit(chosen + [column], split)

    yield from visit([], (ALL_ROWS,))


@lru_cache(maxsize=720)
def column_map(order):
    """Tabulate a permutation of the six bits in a row mask."""
    return bytes(sum(((mask >> column) & 1) << bit
                     for bit, column in enumerate(order))
                 for mask in range(1 << WIDTH)).ljust(256, b"\0")


def key(wing, zero_sizes):
    # Equivalent columns have the same degree and multiset of pair
    # intersections grouped by the other column's degree.
    groups = {}
    for j, column in enumerate(wing):
        overlaps = tuple(sorted((zero_sizes[k], (column & other).bit_count())
                                for k, other in enumerate(wing) if j != k))
        groups.setdefault((zero_sizes[j], overlaps), []).append(j)
    rows = bytes(sum(((column >> row) & 1) << j for j, column in enumerate(wing))
                 for row in range(HEIGHT))
    return min(bytes(sorted(rows.translate(column_map(sum(pieces, ())))))
               for pieces in product(*(permutations(groups[g]) for g in sorted(groups))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weight", type=int, choices=range(39, 46))
    parser.add_argument("--distinct", action="store_true")
    args = parser.parse_args()
    for zeros in combinations_with_replacement(range(3, 8), WIDTH):
        if sum(zeros) != HEIGHT * WIDTH - args.weight:
            continue
        seen = set()
        for wing in generate(zeros):
            if args.distinct:
                signature = key(wing, zeros)
                if signature in seen:
                    continue
                seen.add(signature)
            print(*wing)


if __name__ == "__main__":
    main()
