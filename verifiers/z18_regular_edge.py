"""Necessary corner degree profiles for an 11-regular 18 by 18 solution."""
from itertools import combinations_with_replacement
from math import comb


def profiles(weight):
    for degrees in combinations_with_replacement(range(3, 11), 10):
        if sum(degrees) == weight and sum(comb(d, 3) for d in degrees) <= 240:
            yield degrees[::-1]


def graphical(rows, columns):
    prefix = 0
    for k, degree in enumerate(rows, 1):
        prefix += degree
        if prefix > sum(min(k, column) for column in columns):
            return False
    return True


# The corner is K3,3-free. A row of size d induces a K2,3-free
# submatrix on its d columns with nine other rows. At least
# sum of the d smallest column sizes minus d incidences remain.
def local(rows, columns):
    for d in set(rows):
        lower = sum(columns[-d:]) - d
        average, remainder = divmod(lower, 9)
        if (9 - remainder) * comb(average, 3) + remainder * comb(average + 1, 3) > comb(d, 3):
            return False
    return True


def heaviest_profile(weight, rows, columns, representative):
    # The sum of the eleven edge-block weights through either
    # endpoint is at most eleven times the heaviest block.
    q, remainder = divmod(100 - weight, 7)
    minimum_strip = (7 - remainder) * (q-6) * (q-7) + remainder * (q-5) * (q-6)
    penalties = [sum((d - 5) * (d - 6) for d in p) for p in (rows, columns)]
    if representative and weight == 56 and sum(penalties) > 14:
        return False
    return all(p + minimum_strip <= 11 * weight - 606 for p in penalties)


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weight", type=int, choices=range(56, 63))
    parser.add_argument("--heaviest", action="store_true")
    parser.add_argument("--representative", action="store_true")
    args = parser.parse_args()
    def feasible(weight, rows, columns):
        return (graphical(rows, columns) and local(rows, columns) and local(columns, rows)
                and (not (args.heaviest or args.representative)
                     or heaviest_profile(weight, rows, columns, args.representative)))

    if args.weight:
        ps = list(profiles(args.weight))
        for i, r in enumerate(ps):
            for c in ps[i:]:
                if feasible(args.weight, r, c):
                    print(*r, *c)
        return
    print("weight profiles unordered-profile-pairs")
    for weight in range(56, 63):
        ps = list(profiles(weight))
        pairs = sum(feasible(weight, r, c)
                    for i, r in enumerate(ps) for c in ps[i:])
        print(weight, len(ps), pairs)


if __name__ == "__main__":
    main()
