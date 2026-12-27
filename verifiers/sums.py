"""Direct Sidon definition. Standalone, stdlib only, safe under python -O."""
from collections import defaultdict
from itertools import combinations_with_replacement
import argparse
import fileinput
import re

ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def validate(line):
    family, ns, ks, js, word = line.split()
    if family not in {"cyclic", "interval", "rulers"}:
        raise ValueError("unknown family")
    if any(not re.fullmatch("0|[1-9][0-9]*", x) for x in (ns, ks, js)):
        raise ValueError("non-canonical integer")
    n, k, j = int(ns), int(ks), int(js)
    if not (1 <= n <= 10000 and len(word) == n and 1 <= k <= len(ALPHABET)):
        raise ValueError("invalid length or number of classes")
    packing = family == "rulers"
    if (j > 0) != packing or j > n:
        raise ValueError("invalid mark count")
    classes = defaultdict(list)
    for x, c in enumerate(word):
        if c == "." and packing:
            continue
        if c not in ALPHABET[:k]:
            raise ValueError(f"bad label {c!r}")
        classes[c].append(x)
    if packing and (len(classes) != k or any(len(row) != j for row in classes.values())):
        raise ValueError("wrong class sizes")
    for c, row in classes.items():
        sums = {}
        for a, b in combinations_with_replacement(row, 2):
            t = (a+b) % n if family == "cyclic" else a+b
            if t in sums:
                raise ValueError(f"class {c}: {sums[t]} and {(a,b)} sum to {t}")
            sums[t] = a, b
    return family, n, k, j, word


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("files", nargs="*")
    cli.add_argument("--through", type=int, help="require every modulus 1..N")
    cli.add_argument("--colours", type=int, help="at most this many colours in the cyclic range")
    args = cli.parse_args()
    if (args.through is None) != (args.colours is None):
        cli.error("give both --through and --colours")
    orders = set()
    count = 0
    with fileinput.input(args.files, encoding="ascii") as lines:
        for line in lines:
            try:
                family, n, k, j, _ = validate(line)
            except ValueError as err:
                raise SystemExit(f"{lines.filename()}:{lines.filelineno()}: {err}") from err
            count += 1
            if args.through is not None and family == "cyclic" and k <= args.colours:
                orders.add(n)
    if count == 0:
        raise SystemExit("empty input")
    if args.through is not None:
        if args.through < 1 or not 1 <= args.colours <= len(ALPHABET):
            cli.error("invalid range")
        missing = set(range(1, args.through+1)) - orders
        if missing:
            raise SystemExit(f"missing {sorted(missing)}")
        print(f"Every modulus 1..{args.through} covered with at most {args.colours} colours.")
    print(f"PASS {count} certificates by unordered sums including doubles")


if __name__ == "__main__":
    main()
