"""Try a necessary packing test for each complete load-119 core."""

from itertools import combinations
import sys

ROWS = 17
COLUMNS = 12
ROWS_MASK = (1 << ROWS) - 1


def supports():
    for omissions in (5, 6):
        for indices in combinations(range(ROWS), omissions):
            yield ROWS_MASK ^ sum(1 << i for i in indices)


SUPPORTS = tuple(supports())


def test(core):
    columns = [sum(1 << i for i, row in enumerate(core) if row >> j & 1)
               for j in range(COLUMNS)]
    if any(not 9 <= column.bit_count() <= 11 for column in columns):
        raise ValueError("invalid column size")
    if any((a & b & c & d).bit_count() > 2 for a, b, c, d in combinations(columns, 4)):
        raise ValueError("core cannot occur beside the anchor row")

    triples = {a & b & c for a, b, c in combinations(columns, 3)}
    triples = [mask for mask in triples if mask.bit_count() >= 4]
    pairs = {a & b for a, b in combinations(columns, 2)}
    pairs = [mask for mask in pairs if mask.bit_count() >= 4]
    options = [(mask, mask.bit_count() - 10) for mask in SUPPORTS
               if all((mask & triple).bit_count() < 4 for triple in triples)]
    with_twelve = sum(gain == 2 for _, gain in options)

    def pack(candidates, excess, slots):
        if excess <= 0:
            return True
        if slots == 0:
            return False
        for i, (mask, gain) in enumerate(candidates):
            if gain * slots < excess:
                break
            # Two added columns must meet each pair of core columns
            # in at most three rows. This is a necessary condition.
            remaining = [(other, g) for other, g in candidates[i:]
                         if all((mask & other & pair).bit_count() < 4 for pair in pairs)]
            if pack(remaining, excess - gain, slots - 1):
                return True
        return False

    return len(options), with_twelve, pack(options, 7, 6)


def main():
    for line in sys.stdin:
        index, *rows = map(int, line.split())
        if (len(rows) != ROWS or any(not 0 <= r < 1 << COLUMNS for r in rows)
                or sum(r.bit_count() for r in rows) != 119
                or any(not 4 <= row.bit_count() <= 8 for row in rows)):
            raise ValueError("invalid load-119 core")
        total, with_twelve, found = test(rows)
        print(index, total, with_twelve, int(found), sep="\t")


if __name__ == "__main__":
    main()
