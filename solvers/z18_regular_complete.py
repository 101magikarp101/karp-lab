"""Exact completion of a corner in the 11-regular problem using libz3."""
import argparse
from ctypes import CDLL, c_char_p, c_void_p
from itertools import combinations
import re
from pathlib import Path


def formula(corner, timeout_ms, finite_domain):
    n = 18
    values = [[f"x{i}_{j}" for j in range(n)] for i in range(n)]
    for i in range(n):
        values[0][i] = values[i][0] = str(int(i <= 10))
    for i, row in enumerate(corner, 1):
        for j in range(1, 11):
            values[i][j] = str((row >> (j - 1)) & 1)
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
        for row in lines:
            fixed = row.count("1")
            free = [x for x in row if x not in ("0", "1")]
            bound("at-most", 11 - fixed, free)
            bound("at-least", 11 - fixed, free)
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
    return commands, values, variables


def solve(corner, timeout_ms, finite_domain=False):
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

    commands, values, variables = formula(corner, timeout_ms, finite_domain)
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
        if any(row.count("1") != 11 for row in word + list(map("".join, zip(*word)))):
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
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    lines = args.corners.read_text().splitlines()
    for i, line in enumerate(lines[args.begin:args.end], args.begin):
        corner = list(map(int, line.split()))
        if len(corner) != 10 or not all(0 <= x < 1024 for x in corner):
            raise ValueError("invalid corner")
        status, word = solve(corner, 1000 * args.seconds, args.finite_domain)
        print(i, status, flush=True)
        if word:
            if args.output:
                args.output.write_text("\n".join(word) + "\n")
            else:
                print(*word, sep="\n")
            break


if __name__ == "__main__":
    main()
