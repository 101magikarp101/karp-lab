"""Corner profiles for a 197-one square with one degree-ten line on each side."""
import argparse
from itertools import combinations_with_replacement
from math import comb

from z18_regular_edge import graphical


def profiles(lines, opposite, weight, lower, upper):
    return [degrees[::-1] for degrees in combinations_with_replacement(range(lower, upper + 1), lines)
            if sum(degrees) == weight
            and sum(comb(d, 3) for d in degrees) <= 2 * comb(opposite, 3)]


def local(rows, columns):
    for degree in set(rows):
        if degree < 3:
            continue
        weight = sum(columns[-degree:]) - degree
        low, extra = divmod(weight, len(rows) - 1)
        if ((len(rows) - 1 - extra) * comb(low, 3)
                + extra * comb(low + 1, 3) > comb(degree, 3)):
            return False
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weight", type=int, choices=range(56, 63))
    parser.add_argument("--height", type=int, choices=(9, 10), default=10)
    parser.add_argument("--transpose", action="store_true")
    parser.add_argument("--representative", action="store_true",
                        help="use the good-column penalty bound at weight 56")
    args = parser.parse_args()
    height, weight = args.height, args.weight
    if height == 9:
        rows = profiles(9, 10, weight, 0, 10)
        columns = profiles(10, 9, weight, 0, 9)
    else:
        rows = profiles(10, 10, weight, 3, 8)
        low, extra = divmod(100 - weight, 7)
        needed = (7 - extra) * (low - 6) * (low - 7) + extra * (low - 5) * (low - 6)
        budget = 11 * weight - 606 - needed
        if args.representative and weight == 56:
            budget = min(budget, 6)
        columns = [degrees for degrees in profiles(10, 10, weight, 2, 7)
                   if degrees.count(2) <= 1
                   and sum((d - 5) * (d - 6) for d in degrees) <= budget]
    for a in rows:
        for b in columns:
            if local(a, b) and local(b, a) and graphical(a, b):
                if args.transpose:
                    print(*b, *a, *((0,) if height == 9 else ()))
                else:
                    print(*a, *b)


if __name__ == "__main__":
    main()
