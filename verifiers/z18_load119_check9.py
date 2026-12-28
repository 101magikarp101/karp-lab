"""Check the twelve 9-by-11 profiles by transposing and intersecting rows."""
import sys
from itertools import combinations


def completion(row_degrees, column_degrees):
    width, height = len(column_degrees), len(row_degrees)
    masks = [[s for s in range(1 << width) if s.bit_count() == d]
             for d in range(width + 1)]

    def visit(remaining, ties, chosen):
        depth = len(chosen)
        if depth == height:
            return not any(remaining)
        left = height - depth
        available = sum(1 << i for i, d in enumerate(remaining) if d > 0)
        required = sum(1 << i for i, d in enumerate(remaining) if d == left)
        if max(remaining) > left:
            return False
        minimum = chosen[-1] if depth and row_degrees[depth] == row_degrees[depth-1] else 0
        intersections = [a & b for a, b in combinations(chosen, 2) if (a & b).bit_count() >= 3]
        for s in masks[row_degrees[depth]]:
            if s < minimum or s & ~available or required & ~s or ties & s & ~(s << 1):
                continue
            if any((s & a).bit_count() >= 3 for a in intersections):
                continue
            rest = tuple(d - ((s >> i) & 1) for i, d in enumerate(remaining))
            if visit(rest, ties & ~(s ^ (s << 1)), chosen + [s]):
                return True
        return False

    ties = sum(1 << i for i in range(1, width) if column_degrees[i] == column_degrees[i-1])
    return visit(column_degrees, ties, [])


if __name__ == "__main__":
    count = 0
    for line in sys.stdin:
        fields = tuple(map(int, line.split()))
        if len(fields) != 20 or sum(fields[:9]) != 60 or sum(fields[9:]) != 60:
            raise ValueError("invalid profile")
        if completion(fields[9:], fields[:9]):
            raise SystemExit(f"completion found for {fields}")
        count += 1
    if count != 12:
        raise SystemExit(f"expected 12 profiles, checked {count}")
    print("PASS all twelve profiles are empty")
