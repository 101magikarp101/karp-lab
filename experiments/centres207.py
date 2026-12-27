"""Classify unions of a 13-set and a 12-set equal to zero and 12 free pairs."""

from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
import sys


def sidon(row):
    sums = {(a+b) % 207 for a, b in combinations_with_replacement(row, 2)}
    return len(sums) == len(row)*(len(row)+1)//2


def main():
    cases = Counter()
    supports = set()
    units = [u for u in range(1, 104) if gcd(u, 207) == 1]
    for line in sys.stdin:
        base = list(map(int, line.split()))
        if len(base) != 13 or not sidon(base):
            raise ValueError("bad base")
        for t in range(207):
            a = {(x+t) % 207 for x in base}
            union = a | {-x % 207 for x in a} | {0}
            if len(union) != 25 or not sidon(union - a):
                continue
            kind = "full" if 0 in a else "short"
            cases[kind] += 1
            supports.add(min(tuple(sorted(x*u % 207 for x in union)) for u in units))
    print("Centres in full row:", cases["full"])
    print("Centres in short row:", cases["short"])
    print("Distinct supports up to scaling:", len(supports))


if __name__ == "__main__":
    main()
