#!/usr/bin/env python3
"""Independent Python verifier for Zarankiewicz z(18, 18; 4, 4) binary matrices.

Checks from first principles that an 18x18 {0,1}-matrix contains no all-ones
4x4 submatrix, using two distinct projections (row 4-tuples and column 4-tuples)
and verifying exact dimensions and edge count.
"""

import itertools
import sys
from pathlib import Path


def parse_matrix(text: str, n: int = 18) -> list[str]:
    rows = []
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        rows.append(line)
    if len(rows) != n:
        raise ValueError(f"Expected {n} rows, got {len(rows)}")
    for i, r in enumerate(rows):
        if len(r) != n or any(ch not in "01" for ch in r):
            raise ValueError(f"Row {i} invalid: must be {n} chars of 0/1")
    return rows


def count_k44_by_rows(rows: list[str]) -> tuple[int, tuple[int, ...] | None]:
    n = len(rows)
    masks = [int(r, 2) for r in rows]
    total = 0
    witness = None
    for a, b, c, d in itertools.combinations(range(n), 4):
        inter = masks[a] & masks[b] & masks[c] & masks[d]
        pc = inter.bit_count()
        if pc >= 4:
            # C(pc, 4)
            total += pc * (pc - 1) * (pc - 2) * (pc - 3) // 24
            if witness is None:
                cols = [j for j in range(n) if (inter >> (n - 1 - j)) & 1]
                witness = (a, b, c, d, *cols[:4])
    return total, witness


def count_k44_by_cols(rows: list[str]) -> int:
    n = len(rows)
    col_masks = []
    for c in range(n):
        m = 0
        for r in range(n):
            if rows[r][c] == "1":
                m |= 1 << r
        col_masks.append(m)
    total = 0
    for a, b, c, d in itertools.combinations(range(n), 4):
        pc = (col_masks[a] & col_masks[b] & col_masks[c] & col_masks[d]).bit_count()
        if pc >= 4:
            total += pc * (pc - 1) * (pc - 2) * (pc - 3) // 24
    return total


def main() -> int:
    args = sys.argv[1:]
    min_weight = 0
    paths = []
    i = 0
    while i < len(args):
        if args[i] == "--min-weight":
            min_weight = int(args[i + 1])
            i += 2
        else:
            paths.append(args[i])
            i += 1
    if not paths:
        texts = [("<stdin>", sys.stdin.read())]
    else:
        texts = [(p, Path(p).read_text()) for p in paths]

    for label, txt in texts:
        rows = parse_matrix(txt, 18)
        weight = sum(r.count("1") for r in rows)
        k44_r, witness = count_k44_by_rows(rows)
        k44_c = count_k44_by_cols(rows)
        if k44_r != k44_c:
            print(f"INTERNAL ERROR {label}: row count {k44_r} != col count {k44_c}", file=sys.stderr)
            return 2
        row_degs = [r.count("1") for r in rows]
        col_degs = [sum(rows[r][c] == "1" for r in range(18)) for c in range(18)]
        if k44_r != 0:
            print(
                f"FAIL {label}: weight={weight} k44={k44_r} witness={witness}",
                file=sys.stderr,
            )
            return 1
        if weight < min_weight:
            print(
                f"FAIL {label}: weight={weight} < min_weight={min_weight}",
                file=sys.stderr,
            )
            return 1
        print(
            f"PASS {label}: 18x18 K44-free, weight={weight}, "
            f"row_deg=[{min(row_degs)}..{max(row_degs)}], "
            f"col_deg=[{min(col_degs)}..{max(col_degs)}]"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
