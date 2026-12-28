"""Exact completion of a corner in the 11-regular problem using libz3."""
import argparse
from ctypes import CDLL, c_char_p, c_void_p
from itertools import combinations
import re
from pathlib import Path


def anchored(corner, right=None, bottom=None):
    n = 18
    values = [[f"x{i}_{j}" for j in range(n)] for i in range(n)]
    for i in range(n):
        values[0][i] = values[i][0] = str(int(i <= 10))
    for i, row in enumerate(corner, 1):
        for j in range(1, 11):
            values[i][j] = str((row >> (j - 1)) & 1)
    for masks, transpose in ((right, False), (bottom, True)):
        if masks is None:
            continue
        if len(masks) != 7 or any(not 0 <= m < 1024 for m in masks):
            raise ValueError("invalid strip")
        for j, mask in enumerate(masks, 11):
            for i in range(1, 11):
                value = str((mask >> (i - 1)) & 1)
                if transpose:
                    values[j][i] = value
                else:
                    values[i][j] = value
    return values


def formula(values, degrees, timeout_ms, finite_domain, degree_classes, lex_degrees):
    n = len(values)
    commands = [f"(set-option :timeout {timeout_ms})", "(set-option :produce-models true)"]
    if finite_domain:
        commands.insert(0, "(set-logic QF_FD)")
    variables = [v for row in values for v in row if v not in ("0", "1")]
    commands.extend(f"(declare-const {v} Bool)" for v in variables)

    def bound(op, cap, args):
        if op == "at-most" and cap >= len(args):
            return
        if op == "at-least" and cap <= 0:
            return
        if cap < 0 or cap > len(args):
            commands.append("(assert false)")
            return
        commands.append(f"(assert ((_ {op} {cap}) {' '.join(args)}))")

    def constrain(lines):
        def margin(cells, target):
            fixed = cells.count("1")
            free = [x for x in cells if x not in ("0", "1")]
            bound("at-most", target - fixed, free)
            bound("at-least", target - fixed, free)

        for row, degree in zip(lines, degrees):
            margin(row, degree)
            if degree_classes:
                groups = [[x for x, d in zip(row, degrees) if d == g] for g in (10, 11, 12)]
                difference = {10: 3, 11: 0, 12: -1}[degree]
                # high - low = difference, encoded with positive literals
                # for high and negative literals for low.
                low, _, high = groups
                fixed = high.count("1") + low.count("0")
                terms = [x for x in high if x not in ("0", "1")]
                terms += [f"(not {x})" for x in low if x not in ("0", "1")]
                target = difference + len(low) - fixed
                bound("at-most", target, terms)
                bound("at-least", target, terms)
        for indices in combinations(range(n), 4):
            terms, fixed = [], 0
            for j in range(n):
                cells = [lines[i][j] for i in indices]
                if "0" in cells:
                    continue
                free = [x for x in cells if x != "1"]
                if not free:
                    fixed += 1
                elif len(free) == 1:
                    terms += free
                else:
                    terms.append(f"(and {' '.join(free)})")
            bound("at-most", 3 - fixed, terms)

    constrain(values)
    constrain(list(zip(*values)))
    if lex_degrees:
        # Within the selected classes of interchangeable lines,
        # the least row-major matrix has both orders.
        def literal(value):
            return {"0": "false", "1": "true"}.get(value, value)

        for lines in (values, list(zip(*values))):
            for i in range(1, n):
                if degrees[i] != degrees[i - 1] or degrees[i] not in lex_degrees:
                    continue
                suffix = "true"
                for a, b in reversed(list(zip(lines[i - 1], lines[i]))):
                    x, y = literal(a), literal(b)
                    if x != y:
                        suffix = f"(ite (= {x} {y}) {suffix} (not {x}))"
                commands.append(f"(assert {suffix})")
    return commands, values, variables


def solve(values, degrees, timeout_ms, finite_domain=False, degree_classes=False, lex_degrees=()):
    lib = CDLL("libz3.so.4")
    lib.Z3_mk_config.restype = c_void_p
    lib.Z3_mk_context.argtypes = [c_void_p]
    lib.Z3_mk_context.restype = c_void_p
    lib.Z3_del_config.argtypes = [c_void_p]
    lib.Z3_del_context.argtypes = [c_void_p]
    lib.Z3_eval_smtlib2_string.argtypes = [c_void_p, c_char_p]
    lib.Z3_eval_smtlib2_string.restype = c_char_p
    config = lib.Z3_mk_config()
    context = lib.Z3_mk_context(config)
    lib.Z3_del_config(config)

    def evaluate(commands):
        return lib.Z3_eval_smtlib2_string(context, commands.encode("ascii")).decode("ascii").strip()

    commands, values, variables = formula(values, degrees, timeout_ms, finite_domain, degree_classes, lex_degrees)
    try:
        status = evaluate("\n".join(commands + ["(check-sat)"]))
        if status not in ("sat", "unsat", "unknown"):
            raise ValueError(status)
        if status != "sat":
            return status, None
        reply = evaluate(f"(get-value ({' '.join(variables)}))")
        vars_to_value = dict(re.findall(r"\((x\d+_\d+) (true|false)\)", reply))
        if len(vars_to_value) != len(variables):
            raise ValueError("incomplete model")
        word = ["".join(str(int(vars_to_value[x] == "true")) if x in vars_to_value else x
                        for x in row) for row in values]
        if ([row.count("1") for row in word] != degrees
                or [column.count("1") for column in zip(*word)] != degrees):
            raise ValueError("wrong degree in model")
        for subset in combinations(word, 4):
            if sum(column == ("1",) * 4 for column in zip(*subset)) >= 4:
                raise ValueError("forbidden submatrix in model")
        return status, word
    finally:
        lib.Z3_del_context(context)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corners", type=Path)
    parser.add_argument("--begin", type=int, default=0)
    parser.add_argument("--end", type=int)
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--finite-domain", action="store_true")
    parser.add_argument("--right", nargs=7, type=int)
    parser.add_argument("--bottom", nargs=7, type=int)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    lines = args.corners.read_text().splitlines()
    for i, line in enumerate(lines[args.begin:args.end], args.begin):
        corner = list(map(int, line.split()))
        if len(corner) != 10 or not all(0 <= x < 1024 for x in corner):
            raise ValueError("invalid corner")
        status, word = solve(anchored(corner, args.right, args.bottom), [11] * 18, 1000 * args.seconds, args.finite_domain)
        print(i, status, flush=True)
        if word:
            if args.output:
                args.output.write_text("\n".join(word) + "\n")
            else:
                print(*word, sep="\n")
            break


if __name__ == "__main__":
    main()
