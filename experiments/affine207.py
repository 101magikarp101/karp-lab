"""Check prime-order affine maps and invariance of the 13-mark library."""

from collections import Counter
from math import gcd
import sys

N = 207


def classify():
    counts = Counter()
    for u in range(1, N):
        if gcd(u, N) != 1:
            continue
        for t in range(N):
            if (u, t) == (1, 0):
                continue
            a, b = 1, 0
            for p in range(1, 24):
                a, b = a * u % N, (b * u + t) % N
                if (a, b) == (1, 0):
                    if p in (2, 3, 11, 23):
                        fixed = sum((u*x+t) % N == x for x in range(N))
                        counts[p, fixed] += 1
                        if p == 3:
                            for x in range(N):
                                y = (u*x+t) % N
                                if (2*y - x - (u*y+t)) % N:
                                    raise ValueError("orbit is not an arithmetic progression")
                        if p == 11 and (u % 9 != 1 or t % 9):
                            raise ValueError("orbit leaves a coset modulo 9")
                    break
    print("Prime order, fixed points, maps")
    for key in sorted(counts):
        print(*key, counts[key])


def scan(rows):
    for u in range(2, N):
        if u*u % N != 1:
            continue
        # An invariant image vA+h gives uA+t=A with t=(u-1)h/v.
        largest = max(len({(u*x+t) % N for x in row} & row)
                      for row in rows for t in range(N))
        print(f"u={u} maximum intersection={largest}")
        if largest == 13:
            raise ValueError("invariant full row")


if __name__ == "__main__":
    classify()
    bases = [set(map(int, line.split())) for line in sys.stdin]
    if len(bases) != 493 or any(len(row) != 13 for row in bases):
        raise SystemExit("expected the complete 493-row library on stdin")
    scan(bases)
