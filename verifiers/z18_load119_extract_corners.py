"""Verify a load-119 wing strip and write its corner as eleven row masks."""
from itertools import combinations
import sys


def main():
    unique = set()
    for line in sys.stdin:
        columns = tuple(map(int, line.split()))
        if len(columns) != 17 or any(not 0 <= m < 2048 for m in columns):
            raise ValueError("invalid strip")
        wing, corner = columns[:6], columns[6:]
        if (sum(map(int.bit_count, columns)) != 108
                or not all(4 <= m.bit_count() <= 8 for m in wing)
                or not all(3 <= m.bit_count() <= 7 for m in corner)):
            raise ValueError("invalid column degrees")
        if any((a & b & c).bit_count() > 3 for a, b, c in combinations(columns, 3)):
            raise ValueError("strip contains a four-row triple")
        if any((a & b & c).bit_count() > 2 for a, b, c in combinations(corner, 3)):
            raise ValueError("corner contains an all-one 3 by 3")
        if any((a & b).bit_count() > 5 for a, b in combinations(corner, 2)):
            raise ValueError("corner column intersection exceeds five")
        if any(not 9 <= sum((m >> i) & 1 for m in columns) <= 11 for i in range(11)):
            raise ValueError("invalid row degrees")
        rows = tuple(sorted(sum(((m >> i) & 1) << j for j, m in enumerate(corner))
                            for i in range(11)))
        unique.add(rows)
    for rows in sorted(unique):
        print(*rows)


if __name__ == "__main__":
    main()
