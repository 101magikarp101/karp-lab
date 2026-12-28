"""Degree-profile counts for a 60-mark corner in a degree-12 load-119 core."""
import argparse
from math import comb
from itertools import combinations_with_replacement


def profiles(size, limit, lower, upper, triple_budget):
    for d in combinations_with_replacement(range(lower, upper + 1), size):
        weight = sum(d)
        if weight >= limit and sum(comb(x, 3) for x in d) <= triple_budget:
            yield weight, d


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profiles", type=int, choices=(9, 10, 11))
    args = parser.parse_args()
    for height in (9, 10, 11):
        if args.profiles and height != args.profiles:
            continue
        rows = list(profiles(height, 60, 3, 7, 2 * comb(11, 3)))
        columns = list(profiles(11, 60, height - 8, height, 2 * comb(height, 3)))
        def feasible(row, column):
            row = row[::-1]
            running = 0
            for i, x in enumerate(row, 1):
                running += x
                if running > sum(min(i, d) for d in column):
                    return False
            return True
        for weight in sorted(set(w for w, _ in rows) & set(w for w, _ in columns)):
            r = [p for w, p in rows if w == weight]
            c = [p for w, p in columns if w == weight]
            if args.profiles:
                for a in r:
                    for b in c:
                        if feasible(a, b):
                            print(*a[::-1], *b[::-1])
            else:
                print(height, weight, len(r), len(c), sum(feasible(x, y) for x in r for y in c))


if __name__ == "__main__":
    main()
