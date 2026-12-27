"""Run the second seven-image packing check, optionally one anchor at a time."""

from itertools import combinations
from pathlib import Path
import subprocess
import sys


def cases(rows):
    powers = [pow(55, j, 207) for j in range(11)]
    orbit = [min(u*x % 207 for u in powers) for x in range(207)]
    for b, row in enumerate(rows):
        for h in range(23):
            shifted = [(x+h) % 207 for x in row]
            if any(x % 23 == 0 for x in shifted) or len({orbit[x] for x in shifted}) != 13:
                continue
            for mask in sorted({min(sum(1 << ((j+t) % 11) for j in omit)
                                    for t in range(11))
                                for omit in combinations(range(11), 4)}):
                yield b, h, mask


def load_counts(rows):
    """Check that the saved tables cover exactly the generated cases."""
    keys = list(cases(rows))
    if len(keys) != 120 or len(set(keys)) != 120:
        raise ValueError("unexpected number of distinct cases")
    expected = {}
    for b in sorted({key[0] for key in keys}):
        path = Path(f"experiments/seven-{b}.tsv")
        for line in path.read_text().splitlines()[1:]:
            i, t, omitted, count, maximum = map(int, line.split())
            key = i, t, omitted
            if i != b or maximum != 7 or key in expected or count < maximum:
                raise ValueError(f"invalid entry in {path} for {key}")
            expected[key] = count
    if set(expected) != set(keys):
        raise ValueError("case list differs from the primary tables")
    return expected


def main():
    library = Path("build/207.txt")
    rows = [list(map(int, line.split())) for line in library.read_text().splitlines()]
    expected = load_counts(rows)
    keys = sorted(expected)
    if len(sys.argv) == 3:
        anchor = tuple(map(int, sys.argv[1:]))
        keys = [k for k in keys if k[:2] == anchor]
        if len(keys) != 30:
            raise SystemExit("unknown anchor")
    elif len(sys.argv) != 1:
        raise SystemExit("usage: checkseven.py [base shift]")
    print("base\tshift\tomitted\tcandidates\teight", flush=True)
    for key in keys:
        with library.open() as f:
            result = subprocess.run(["build/seven207", *map(str, key)], stdin=f,
                                    capture_output=True, check=True, text=True)
        case = tuple(map(int, result.stdout.split()))
        if len(case) != 5 or case[:3] != key or case[-1]:
            raise SystemExit(f"unexpected output {case}")
        if expected[key] != case[3]:
            raise SystemExit(f"candidate count differs for {key}")
        print(*case, sep="\t", flush=True)


if __name__ == "__main__":
    main()
