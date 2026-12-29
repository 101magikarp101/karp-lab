"""Check degree-class neighbourhood patterns by exact integer feasibility."""
import argparse
from collections import Counter
from ctypes import CDLL, c_char_p, c_void_p
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from pathlib import Path

from z18_degree197 import CAP, caps


def patterns(degrees, available, degree, minimum):
    """Enumerate count vectors obeying the load cap for every prefix."""
    def visit(index, left, value, chosen):
        if index == len(degrees):
            if not left and value >= minimum:
                yield chosen
            return
        before = degree - left
        step = degrees[index] - 1
        for count in range(min(left, available[index]) + 1):
            if count and value + count * step > CAP[before + count]:
                break
            yield from visit(index + 1, left - count, value + step * count, chosen + (count,))

    yield from visit(0, degree, 0, ())


@lru_cache(maxsize=1024)
def summary(profile):
    groups = sorted(Counter(profile).items(), reverse=True)
    degrees, counts = map(tuple, zip(*groups))
    moment = sum(d * (d - 1) for d in profile)
    return degrees, counts, moment, caps(profile)


def linear(terms):
    terms = [(coefficient, name) for coefficient, name in terms if coefficient]
    if not terms:
        return "0"
    parts = [name if coefficient == 1 else f"(* {coefficient} {name})"
             for coefficient, name in terms]
    return parts[0] if len(parts) == 1 else f"(+ {' '.join(parts)})"


def brute_patterns(degrees, available, degree, minimum):
    for vector in product(*(range(n + 1) for n in available)):
        if sum(vector) != degree:
            continue
        prefix = 0
        size = 0
        legal = True
        for d, count in zip(degrees, vector):
            for _ in range(count):
                prefix += d - 1
                size += 1
                legal &= prefix <= CAP[size]
        if legal and prefix >= minimum:
            yield vector


def balanced(lines, weight, moment):
    size, rest = divmod(weight, lines)
    return (lines-rest) * moment(size) + rest * moment(size+1)


@lru_cache(maxsize=None)
def corner_cap(rows, columns):
    if rows > columns:
        return corner_cap(columns, rows)
    if (rows, columns) == (9, 10):
        return 55
    if (rows, columns) == (10, 10):
        return 60
    triple = lambda d: comb(d, 3)
    for weight in range(rows * columns, -1, -1):
        if (balanced(rows, weight, triple) <= 2 * comb(columns, 3)
                and balanced(columns, weight, triple) <= 2 * comb(rows, 3)):
            return weight
    raise AssertionError("the empty corner is feasible")


def enough_cycles(own, degrees, vector):
    load = sum((degree - 1) * count for degree, count in zip(degrees, vector))
    minimum = balanced(17, load, lambda d: d * (d-1))
    return sum(corner_cap(own-1, degree-1) * count for degree, count in zip(degrees, vector)) >= minimum


def neighbourhood_model(first, second, milliseconds, strong_unions=False,
                       mixed_four=False, brute=False, cycle_bounds=False):
    deg_a, count_a, moment_a, cap_a = summary(first)
    deg_b, count_b, moment_b, cap_b = summary(second)
    charges_a = sum(d * (d - 14) + 143 - cap_b[d] for d in first)
    charges_b = sum(d * (d - 14) + 143 - cap_a[d] for d in second)
    residual_a = 13 + moment_a - moment_b - charges_a
    residual_b = 13 + moment_b - moment_a - charges_b
    if min(residual_a, residual_b) < 0:
        return None, 0

    commands = ["(set-logic QF_LIA)", f"(set-option :timeout {milliseconds})"]
    variable_count = 0

    def side(directions, own_degrees, own_counts, other_degrees, other_counts, cap, residual):
        nonlocal variable_count
        tables = []
        for i, (own, count) in enumerate(zip(own_degrees, own_counts)):
            table = []
            vectors = list(patterns(other_degrees, other_counts, own, cap[own] - residual))
            if brute and sorted(vectors) != sorted(brute_patterns(
                    other_degrees, other_counts, own, cap[own] - residual)):
                raise ValueError("neighbourhood pattern mismatch")
            if cycle_bounds:
                vectors = [v for v in vectors if enough_cycles(own, other_degrees, v)]
            for j, vector in enumerate(vectors):
                name = f"{directions}{i}_{j}"
                commands.extend([f"(declare-const {name} Int)", f"(assert (>= {name} 0))"])
                table.append((vector, name))
            if not table:
                return None
            variable_count += len(table)
            commands.append(f"(assert (= {linear((1,n) for _,n in table)} {count}))")
            tables.append(table)

        # A four-set of vertices on the opposite side has at most
        # three common neighbours. Also bound the intersections of
        # any four neighbourhoods by their degrees in each union.
        indices = range(len(other_degrees))
        max_groups = len(other_degrees) if strong_unions else 2
        for group_count in range(1, max_groups + 1):
            for group in combinations(indices, group_count):
                size = sum(other_counts[j] for j in group)
                if size < 4:
                    continue
                weighted = [[(sum(vector[j] for j in group), name)
                             for vector, name in table] for table in tables]
                maxima = [max(value for value, _ in table) for table in weighted]
                budget = 3 * comb(size, 4)
                if sum(count * comb(value, 4) for count, value in zip(own_counts, maxima)) > budget:
                    terms = [(comb(value, 4), name) for table in weighted for value, name in table]
                    commands.append(f"(assert (<= {linear(terms)} {budget}))")

                limit = 3 * size + 3
                top = sorted((value for value, count in zip(maxima, own_counts)
                              for _ in range(min(count, 4))), reverse=True)[:4]
                if strong_unions and sum(top) > limit:
                    terms = []
                    for pivot in range(limit // 4 + 1):
                        above = [(max(0, value - pivot), name)
                                 for table in weighted for value, name in table]
                        terms.append(f"(<= {linear(above)} {limit - 4 * pivot})")
                    commands.append(f"(assert (or {' '.join(terms)}))")
        if mixed_four:
            for types in combinations_with_replacement(indices, 4):
                multiplicities = Counter(types)
                budget = 3 * prod(comb(other_counts[j], n) for j, n in multiplicities.items())
                if not budget:
                    continue
                weighted = [[(prod(comb(vector[j], n) for j, n in multiplicities.items()), name)
                             for vector, name in table] for table in tables]
                upper = sum(count * max(value for value, _ in table)
                            for count, table in zip(own_counts, weighted))
                if upper > budget:
                    terms = [term for table in weighted for term in table]
                    commands.append(f"(assert (<= {linear(terms)} {budget}))")
        return tables

    lhs = side("a", deg_a, count_a, deg_b, count_b, cap_b, residual_a)
    rhs = side("b", deg_b, count_b, deg_a, count_a, cap_a, residual_b)
    if lhs is None or rhs is None:
        return None, variable_count
    for i, table_a in enumerate(lhs):
        for j, table_b in enumerate(rhs):
            from_a = linear((values[j], name) for values, name in table_a)
            from_b = linear((values[i], name) for values, name in table_b)
            commands.append(f"(assert (= {from_a} {from_b}))")
    commands.append("(check-sat)")
    return "\n".join(commands).encode("ascii"), variable_count


class Z3:
    def __init__(self):
        self.lib = CDLL("libz3.so.4")
        self.lib.Z3_mk_config.restype = c_void_p
        self.lib.Z3_mk_context.argtypes = [c_void_p]
        self.lib.Z3_mk_context.restype = c_void_p
        self.lib.Z3_eval_smtlib2_string.argtypes = [c_void_p, c_char_p]
        self.lib.Z3_eval_smtlib2_string.restype = c_char_p
        self.lib.Z3_del_context.argtypes = [c_void_p]
        self.lib.Z3_del_config.argtypes = [c_void_p]

    def check(self, program):
        config = self.lib.Z3_mk_config()
        context = self.lib.Z3_mk_context(config)
        self.lib.Z3_del_config(config)
        try:
            status = self.lib.Z3_eval_smtlib2_string(context, program).decode("ascii").strip()
        finally:
            self.lib.Z3_del_context(context)
        if status not in {"sat", "unsat", "unknown"}:
            raise ValueError(status)
        return status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path)
    parser.add_argument("--begin", type=int, default=0)
    parser.add_argument("--end", type=int)
    parser.add_argument("--milliseconds", type=int, default=250)
    parser.add_argument("--maximum-at-least", type=int, default=0)
    parser.add_argument("--maximum-at-most", type=int, default=18)
    parser.add_argument("--strong-unions", action="store_true")
    parser.add_argument("--mixed-four", action="store_true")
    parser.add_argument("--brute-patterns", action="store_true")
    parser.add_argument("--cycle-bounds", action="store_true")
    parser.add_argument("--indices", type=Path, help="file of selected input indices")
    args = parser.parse_args()
    z3 = Z3()
    lines = args.pairs.read_text().splitlines()
    end = len(lines) if args.end is None else args.end
    if not 0 <= args.begin < end <= len(lines) or args.milliseconds <= 0:
        parser.error("invalid range or time limit")
    selected = (set(map(int, args.indices.read_text().split())) if args.indices else None)
    for i in range(args.begin, end):
        if selected is not None and i not in selected:
            continue
        first, second = (tuple(map(int, text.split())) for text in lines[i].split("\t"))
        if not args.maximum_at_least <= max(*first, *second) <= args.maximum_at_most:
            continue
        program, count = neighbourhood_model(first, second, args.milliseconds, args.strong_unions,
                                             args.mixed_four, args.brute_patterns, args.cycle_bounds)
        print(i, max(*first, *second), count, "unsat" if program is None else z3.check(program),
              sep="\t", flush=True)


if __name__ == "__main__":
    main()
