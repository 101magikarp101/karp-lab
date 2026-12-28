"""Generate wings at an edge joining two degree-twelve vertices."""
import argparse
from itertools import combinations, combinations_with_replacement, permutations, product

HEIGHT = 11
WIDTH = 6
ALL_ROWS = (1 << HEIGHT) - 1


def orbit_masks(groups, size):
    if not groups:
        if size == 0:
            yield 0
        return
    first, *rest = groups
    remaining = sum(group.bit_count() for group in rest)
    for count in range(max(0, size - remaining), min(size, first.bit_count()) + 1):
        unused = first
        for _ in range(count):
            unused &= unused - 1
        chosen = first ^ unused
        for continuation in orbit_masks(rest, size - count):
            yield chosen | continuation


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
            split = [part for group in groups for part in (group & ~column, group & column) if part]
            yield from visit(chosen + [column], split)

    yield from visit([], [ALL_ROWS])


def canonical_orders(zero_sizes):
    groups = [[i for i, value in enumerate(zero_sizes) if value == size]
              for size in sorted(set(zero_sizes))]
    for pieces in product(*(permutations(group) for group in groups)):
        yield sum(pieces, ())


def column_maps(zero_sizes):
    """Tabulate the effect of each allowed column order on a row mask."""
    for order in canonical_orders(zero_sizes):
        yield bytes(sum(((mask >> column) & 1) << bit
                        for bit, column in enumerate(order))
                    for mask in range(1 << WIDTH)).ljust(256, b"\0")


def key(wing, maps):
    rows = bytes(sum(((column >> row) & 1) << j for j, column in enumerate(wing))
                 for row in range(HEIGHT))
    return min(bytes(sorted(rows.translate(table))) for table in maps)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weight", type=int, choices=range(39, 46))
    parser.add_argument("--distinct", action="store_true")
    args = parser.parse_args()
    for zeros in combinations_with_replacement(range(3, 8), WIDTH):
        if sum(zeros) != HEIGHT * WIDTH - args.weight:
            continue
        seen = set()
        maps = list(column_maps(zeros)) if args.distinct else None
        for wing in generate(zeros):
            if maps:
                signature = key(wing, maps)
                if signature in seen:
                    continue
                seen.add(signature)
            print(*wing)


if __name__ == "__main__":
    main()
