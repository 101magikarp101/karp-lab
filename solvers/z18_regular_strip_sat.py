"""Enumerate possible regular strips with a fixed corner using libz3."""
import argparse
from ctypes import CDLL, c_char_p, c_void_p
from itertools import combinations
from pathlib import Path
import re
import sys


def formula(rows, variables, timeout):
    columns = [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(10)]
    commands = ["(set-logic QF_FD)", f"(set-option :timeout {timeout})"]
    commands += [f"(declare-const {x} Bool)" for line in variables for x in line]

    def bound(terms, count, direction):
        if direction == "at-most" and count >= len(terms):
            return
        if direction == "at-least" and count <= 0:
            return
        if count < 0 or count > len(terms):
            commands.append("(assert false)")
        else:
            commands.append(f"(assert ((_ {direction} {count}) {' '.join(terms)}))")

    for i, row in enumerate(rows):
        d = 10 - row.bit_count()
        bound(variables[i], d, "at-most")
        bound(variables[i], d, "at-least")
    for strip_col in zip(*variables):
        bound(strip_col, 4, "at-least")
    for j in range(6):
        suffix = "true"
        for row in reversed(variables):
            a, b = row[j], row[j+1]
            suffix = f"(ite (= {a} {b}) {suffix} (not {a}))"
        commands.append(f"(assert {suffix})")
    for group in combinations(range(10), 4):
        mask = sum(1 << i for i in group)
        fixed = sum(column & mask == mask for column in columns)
        terms = ["(and " + " ".join(variables[i][j] for i in group) + ")" for j in range(7)]
        bound(terms, 2-fixed, "at-most")

    # The corner is anchored at a globally heaviest edge. Each other
    # edge at its anchor column also respects this bound.
    weight = sum(r.bit_count() for r in rows)
    for i in range(10):
        constant = sum(c.bit_count() for j, c in enumerate(columns) if rows[i] >> j & 1)
        terms = [f"(and {variables[i][j]} {variables[k][j]})"
                 for k in range(10) if i != k for j in range(7)]
        bound(terms, weight-constant, "at-most")
    return "\n".join(commands)


def models(code, variables, limit):
    z3 = CDLL("libz3.so.4")
    z3.Z3_mk_config.restype = c_void_p
    z3.Z3_mk_context.argtypes = [c_void_p]
    z3.Z3_mk_context.restype = c_void_p
    z3.Z3_eval_smtlib2_string.argtypes = [c_void_p, c_char_p]
    z3.Z3_eval_smtlib2_string.restype = c_char_p
    z3.Z3_del_context.argtypes = [c_void_p]
    z3.Z3_del_config.argtypes = [c_void_p]
    config = z3.Z3_mk_config()
    context = z3.Z3_mk_context(config)
    z3.Z3_del_config(config)

    def evaluate(text):
        return z3.Z3_eval_smtlib2_string(context, text.encode("ascii")).decode("ascii").strip()

    try:
        evaluate(code)
        query = "(get-value (" + " ".join(x for row in variables for x in row) + "))"
        for _ in range(limit):
            status = evaluate("(check-sat)")
            if status != "sat":
                if status not in ("unknown", "unsat"):
                    raise ValueError(status)
                print(status, file=sys.stderr, flush=True)
                return
            reply = evaluate(query)
            matches = re.findall(r"\(x(\d+)_(\d+) (true|false)\)", reply)
            if len(matches) != 70:
                raise ValueError("incomplete model")
            columns = [0] * 7
            terms = []
            for i, j, value in matches:
                term = f"x{i}_{j}"
                if value == "true":
                    columns[int(j)] |= 1 << int(i)
                    term = f"(not {term})"
                terms.append(term)
            yield columns
            evaluate(f"(assert (or {' '.join(terms)}))")
    finally:
        z3.Z3_del_context(context)


def check(rows, wing):
    core = [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(10)]
    merged = core + wing
    if any((a & b & c).bit_count() > 3 for a, b, c in combinations(merged, 3)):
        raise ValueError("bad triple")
    if any(sum((x >> i) & 1 for x in merged) != 10 for i in range(10)):
        raise ValueError("bad row margin")
    if min(x.bit_count() for x in wing) < 4:
        raise ValueError("bad column margin")
    weight = sum(r.bit_count() for r in rows)
    for i in range(10):
        corner_part = sum(c.bit_count() for c in core if c >> i & 1)
        strip_part = sum(c.bit_count() - 1 for c in wing if c >> i & 1)
        if corner_part + strip_part > weight:
            raise ValueError("violated maximal-anchor condition")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corners", type=Path)
    parser.add_argument("--transpose", action="store_true")
    parser.add_argument("--seconds", type=int, default=10)
    parser.add_argument("--limit", type=int, default=128)
    args = parser.parse_args()
    variables = [[f"x{i}_{j}" for j in range(7)] for i in range(10)]
    for k, line in enumerate(args.corners.read_text().splitlines()):
        rows = list(map(int, line.split()))
        if len(rows) != 10 or any(not 0 <= r < 1024 for r in rows):
            raise ValueError("invalid corner")
        if args.transpose:
            rows = [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(10)]
        for wing in models(formula(rows, variables, args.seconds * 1000), variables, args.limit):
            check(rows, wing)
            print(k, *wing, flush=True)


if __name__ == "__main__":
    main()
