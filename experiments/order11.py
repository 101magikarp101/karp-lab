"""Test the remaining space after developing a 13-set in eleven colours."""

from collections import Counter
import sys


def orbit(x):
    # The unit 55 has order 11 modulo 207. Label each orbit by its minimum.
    return min(x * pow(55, i, 207) % 207 for i in range(11))


def main():
    labels = [orbit(x) for x in range(207)]
    fixed = {x for x in range(207) if 55 * x % 207 == x}
    sizes = Counter()
    for line in sys.stdin:
        row = list(map(int, line.split()))
        if len(row) != 13 or len(set(row)) != 13 or any(x < 0 or x >= 207 for x in row):
            raise SystemExit("expected 13 distinct marks in 0..206")
        for t in range(207):
            # Scaling permutes the orbits and preserves the fixed set.
            touched = {labels[(x + t) % 207] for x in row}
            sizes[len(touched - fixed)] += 1
    if not sizes:
        raise SystemExit("empty library")
    print(f"Checked {sizes.total()} translated bases.")
    print(f"Minimum number of length-11 orbits met: {min(sizes)}")
    print(f"Rows meeting at most five such orbits: {sum(sizes[i] for i in range(6))}")


if __name__ == "__main__":
    main()
