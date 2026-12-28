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


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weight", type=int, choices=range(56, 63))
    args = parser.parse_args()
    if args.weight:
        ps = list(profiles(args.weight))
        for i, r in enumerate(ps):
            for c in ps[i:]:
                if graphical(r, c) and local(r, c) and local(c, r):
                    print(*r, *c)
        return
    print("weight profiles unordered-profile-pairs")
    for weight in range(56, 63):
        ps = list(profiles(weight))
        pairs = sum(graphical(r, c) and local(r, c) and local(c, r)
                    for i, r in enumerate(ps) for c in ps[i:])
        print(weight, len(ps), pairs)


if __name__ == "__main__":
    main()
