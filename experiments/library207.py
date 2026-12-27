"""Restore the search order or check the orbits of an independent enumeration."""

from hashlib import sha256
from itertools import combinations_with_replacement
import json
from math import gcd
from pathlib import Path
import sys

SHA = "82b30f76bb702b2345c75359fe4b7d66487eb06b6fa2b618673230ae0af6eddb"
SOURCE = Path(__file__).with_suffix(".txt")


def read(lines):
    for line in lines:
        a = tuple(map(int, line.split()))
        if len(a) != 13 or not (0 <= min(a) and max(a) < 207):
            raise ValueError("invalid row")
        if len({(x+y) % 207 for x, y in combinations_with_replacement(a, 2)}) != 91:
            raise ValueError("invalid sums")
        yield a


def canonical(a):
    # For each scale, translate each image point to zero. The least
    # sorted image necessarily starts at zero. Because some difference
    # is a unit it also has second mark one.
    best = None
    for u in range(1, 207):
        if gcd(u, 207) != 1:
            continue
        image = {x*u % 207 for x in a}
        for x in image:
            if (x+1) % 207 in image:
                row = tuple(sorted((z-x) % 207 for z in image))
                best = row if best is None else min(row, best)
    return best


def restore(path):
    rows = list(read(SOURCE.read_text().splitlines()))
    # The original C++ output has a space after every integer.
    data = "".join(" ".join(map(str, row))+" \n" for row in rows).encode()
    if len(rows) != 493 or sha256(data).hexdigest() != SHA:
        raise ValueError("unexpected library digest")
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f"keeping existing different file {path}")
    else:
        with path.open("xb") as out:
            out.write(data)
    print(f"{path} matches {SHA}")


def compare(lines, summary=None):
    expected = list(read(SOURCE.read_text().splitlines()))
    keys = {canonical(a) for a in expected}
    if len(expected) != 493 or len(keys) != 493 or keys != set(expected):
        raise ValueError("noncanonical or duplicate base")
    seen = set()
    total = 0
    for a in read(lines):
        total += 1
        seen.add(canonical(a))
    if summary is not None:
        log = [json.loads(line) for line in summary.read_text().splitlines()]
        if (len(log) != 4 or [r["forced"] for r in log[:-1]] != [3, 4, 0] or
                log[-1] != dict(p=207, goal=13, witnesses=total, complete=True)):
            raise ValueError("incomplete or inconsistent distance search")
    if seen != keys:
        raise ValueError(f"missing {len(keys-seen)}, extra {len(seen-keys)}")
    print(f"PASS {total} input witnesses in exactly {len(seen)} affine orbits")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--compare"] and len(sys.argv) in (2, 3):
        compare(sys.stdin, Path(sys.argv[2]) if len(sys.argv) == 3 else None)
    elif not sys.argv[1:]:
        restore(Path("build/207.txt"))
    else:
        raise SystemExit("usage: python3 experiments/library207.py [--compare [summary.jsonl]]")
