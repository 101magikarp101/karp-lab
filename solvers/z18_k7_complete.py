"""Search one degree-11 middle block for the k=7 weight-198 case."""
import argparse
from itertools import combinations_with_replacement
from pathlib import Path
from z18_regular_complete import solve

CORES = ((1, 1, 1, 14), (1, 1, 2, 13), (1, 7, 7, 14), (1, 14, 14, 14))
DEGREES = [11] * 4 + [10] * 7 + [12] * 7


def strips(target):
    odd = [r for r in range(16) if r.bit_count() in (1, 3)]
    return [
        sorted(seq, key=lambda r: tuple((r >> j) & 1 for j in range(4)))
        for seq in combinations_with_replacement(odd, 7)
        if all(sum((r >> j) & 1 for r in seq) == target[j] for j in range(4))
    ]


def instance(index, strip_id):
    values = [[f"x{i}_{j}" for j in range(18)] for i in range(18)]
    for i, row in enumerate(CORES[index]):
        for j in range(4):
            values[i][j] = str((row >> j) & 1)
    if strip_id is None:
        return values

    by_col = strips([(11 - sum((r >> j) & 1 for r in CORES[index])) // 2
                     for j in range(4)])
    by_row = strips([(11 - r.bit_count()) // 2 for r in CORES[index]])
    if not 0 <= strip_id < len(by_col) ** 2 * len(by_row) ** 2:
        raise ValueError("strip configuration out of range")
    for transpose, choices in ((False, by_col), (True, by_row)):
        for first in (4, 11):
            strip_id, k = divmod(strip_id, len(choices))
            for i, row in enumerate(choices[k], first):
                for j in range(4):
                    # The solver orders outer rows and columns
                    # lexicographically, with middle coordinates first.
                    bit = str((row >> j) & 1)
                    if transpose:
                        values[j][i] = bit
                    else:
                        values[i][j] = bit
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=int, choices=range(len(CORES)), required=True)
    parser.add_argument("--strip", type=int)
    parser.add_argument("--seconds", type=int, default=300)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    status, word = solve(instance(args.core, args.strip), DEGREES, args.seconds * 1000,
                         finite_domain=True, degree_classes=True)
    print(args.core, args.strip, status, flush=True)
    if word and args.output:
        args.output.write_text("\n".join(word) + "\n")
    elif word:
        print(*word, sep="\n")


if __name__ == "__main__":
    main()
