"""Choose a strip orientation for each corner, preserving input indices."""
import sys
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import prod


def transpose(rows):
    return [sum(((row >> j) & 1) << i for i, row in enumerate(rows))
            for j in range(10)]


@lru_cache(maxsize=None)
def degree_profiles(weight):
    profiles = []
    for sizes in combinations_with_replacement(range(4, 11), 7):
        if sum(sizes) != 100 - weight:
            continue
        penalty = sum((d - 6) * (d - 7) for d in sizes)
        if penalty > 11 * weight - 606:
            continue
        rows = []
        for size in range(8):
            costs = sorted(sum(sizes[i] - 1 for i in subset)
                           for subset in combinations(range(7), size))
            rows.append([sum(cost <= limit for cost in costs) for limit in range(64)])
        profiles.append((penalty, rows))
    return profiles


def score(rows, columns, weight):
    degrees = [column.bit_count() for column in columns]
    penalty = sum((d - 5) * (d - 6) for d in degrees)
    loads = [sum(d for j, d in enumerate(degrees) if row >> j & 1)
             for row in rows]
    slack = sorted(weight - load - 5 * (10 - row.bit_count())
                   for row, load in zip(rows, loads))
    budget = 11 * weight - 606 - penalty
    caps = [weight - load for load in loads]
    needs = [10 - row.bit_count() for row in rows]
    bound = 0
    if min(caps) >= 0:
        for cost, options in degree_profiles(weight):
            if cost <= budget:
                bound += prod(options[n][min(c, 63)] for n, c in zip(needs, caps))
    return -bound, penalty, tuple(-n for n in slack)


if __name__ == "__main__":
    for line in sys.stdin:
        rows = list(map(int, line.split()))
        if len(rows) != 10 or any(not 0 <= mask < 1024 for mask in rows):
            raise ValueError("invalid corner")
        columns = transpose(rows)
        weight = sum(row.bit_count() for row in rows)
        print(*(columns if score(columns, rows, weight) > score(rows, columns, weight)
                else rows))
