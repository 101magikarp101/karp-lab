"""Finish a ten-neighbour load-104 core at weight 197.

The excess-four exclusion for load 104 forces the other eight columns
to have at least ten marks each and the anchor to have degree ten.
"""

import argparse
from itertools import combinations
from pathlib import Path
import sys

ROWS = 17
WIDTH = 10


def masks_of_size(size):
    for indices in combinations(range(ROWS), size):
        yield sum(1 << i for i in indices)


def intersections(columns, order):
    return {common for group in combinations(columns, order)
            if (common := intersect(group)).bit_count() >= 4}


def intersect(group):
    result = (1 << ROWS) - 1
    for mask in group:
        result &= mask
    return result


def complete(rows, candidates):
    old = [sum(1 << i for i, row in enumerate(rows) if row >> j & 1) for j in range(WIDTH)]
    if any((a & b & c).bit_count() >= 4 for a, b, c in combinations(rows, 3)):
        raise ValueError("the supplied core has a forbidden rectangle through the anchor row")
    blocked = intersections(old, 3)
    high = {degree: [m for m in candidates[degree] if legal(m, blocked)]
            for degree in (11, 12, 13)}

    def fill_tens(prefix, pool):
        remaining = 18 - len(prefix)
        if remaining == 0:
            return prefix
        pair_intersections = intersections(prefix, 2)
        for i, column in enumerate(pool):
            newly_blocked = {pair & column for pair in pair_intersections
                             if (pair & column).bit_count() >= 4}
            following = [m for m in pool[i:] if legal(m, newly_blocked)]
            result = fill_tens(prefix + [column], following)
            if result is not None:
                return result
        return None

    def place_high(prefix, degrees, lower=0):
        if not degrees:
            tests = intersections(prefix, 3)
            allowed = [m for m in candidates[10] if legal(m, tests)]
            return fill_tens(prefix, allowed)
        degree, *rest = degrees
        tests = intersections(prefix, 3)
        for i in range(lower, len(high[degree])):
            column = high[degree][i]
            if legal(column, tests):
                next_lower = i if rest and rest[0] == degree else 0
                result = place_high(prefix + [column], rest, next_lower)
                if result is not None:
                    return result
        return None

    # The eight added columns have total weight 83.
    for degrees in ((13,), (12, 11), (11, 11, 11)):
        result = place_high(old, degrees)
        if result is not None:
            return ["1" * WIDTH + "0" * (18 - WIDTH)] + [
                "".join(str(column >> i & 1) for column in result) for i in range(ROWS)]
    return None


def legal(column, blocked):
    return all((column & test).bit_count() <= 3 for test in blocked)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    candidates = {d: list(masks_of_size(d)) for d in range(10, 14)}
    for index, line in enumerate(sys.stdin):
        rows = [int(value) for value in line.split()]
        if (len(rows) != ROWS or any(not 0 <= row < 1 << WIDTH for row in rows)
                or sum(row.bit_count() for row in rows) != 104):
            raise ValueError("expected seventeen ten-bit rows of total weight 104")
        word = complete(rows, candidates)
        print(index, "sat" if word else "empty", flush=True)
        if word:
            args.out.write_text("\n".join(word) + "\n")
            break


if __name__ == "__main__":
    main()
