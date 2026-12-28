"""Exclude dense load-119 corners by bounding the size of every outside row."""
import argparse
from itertools import combinations
from pathlib import Path


def reverse(rows, height):
    if len(rows) != 11 or any(row < 0 or row >= 1 << height for row in rows):
        raise ValueError("invalid transposed corner")
    return [sum(((row >> i) & 1) << j for j, row in enumerate(rows))
            for i in range(height)]


def check(rows, height):
    if len(rows) != height or any(row < 0 or row >= 2048 for row in rows):
        raise ValueError("invalid corner")
    if any((a & b & c).bit_count() >= 3 for a, b, c in combinations(rows, 3)):
        raise ValueError("corner contains an all-one 3 by 3")
    weight = sum(row.bit_count() for row in rows)
    intersections = [a & b for a, b in combinations(rows, 2)]
    sizes = [row.bit_count() for row in range(2048)
             if 4 <= row.bit_count() <= 8
             and all((row & shared).bit_count() <= 3 for shared in intersections)]
    maximum = max(sizes, default=0)
    required = 119 - weight - height
    if maximum * (17 - height) >= required:
        raise SystemExit(f"row size bound insufficient for {rows}")
    print(weight, len(sizes), maximum, required)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--height", type=int, choices=(9, 10, 11), default=10)
    parser.add_argument("--transposed", action="store_true")
    args = parser.parse_args()
    for line in args.path.read_text().splitlines():
        rows = [int(value) for value in line.split()]
        if args.transposed:
            rows = reverse(rows, args.height)
        check(rows, args.height)


if __name__ == "__main__":
    main()
