"""Search for a 197-one square with a Boolean encoding of four-row intersections."""

import argparse
from itertools import combinations, product
from pathlib import Path

from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver

ORDER = 18
WEIGHT = 197


def read_matrix(path):
    rows = path.read_text().splitlines()
    if len(rows) != ORDER or any(len(row) != ORDER or set(row) - {"0", "1"} for row in rows):
        raise ValueError("expected 18 rows of 18 binary digits")
    return [[int(cell) for cell in row] for row in rows]


def fixed_core(path):
    masks = [int(value) for value in path.read_text().split()]
    if len(masks) != 17 or any(not 0 <= mask < 1024 for mask in masks):
        raise ValueError("expected 17 ten-bit masks")
    fixed = {(0, j): 1 for j in range(10)}
    fixed.update({(i, j): (mask >> j) & 1 for i, mask in enumerate(masks, 1) for j in range(10)})
    return fixed


class Encoding:
    def __init__(self, fixed, target):
        self.ids = IDPool()
        self.cnf = CNF()
        self.fixed = fixed
        self.cells = {(i, j): self.ids.id(("cell", i, j)) for i, j in
                      product(range(ORDER), repeat=2) if (i, j) not in fixed}
        self.at_most([-v for v in self.cells.values()], len(self.cells) + sum(fixed.values()) - target)

    def at_most(self, literals, limit):
        if limit < 0:
            self.cnf.append([])
        elif limit < len(literals):
            self.cnf.extend(CardEnc.atmost(literals, bound=limit, vpool=self.ids,
                                          encoding=EncType.seqcounter))

    def set_margins(self, row_degrees, column_degrees, use_load_bounds=False):
        positions = [[(i, j) for j in range(ORDER)] for i in range(ORDER)]
        transposed = list(zip(*positions))
        for lines, degrees, opposite in ((positions, row_degrees, column_degrees),
                                         (transposed, column_degrees, row_degrees)):
            baseline = min(opposite)
            for line, target in zip(lines, degrees):
                forced = sum(self.fixed.get(p, 0) for p in line)
                terms = [self.cells[p] for p in line if p in self.cells]
                self.at_most(terms, target - forced)
                self.at_most([-v for v in terms], len(terms) + forced - target)
                if not use_load_bounds:
                    continue
                cap = load_cap(target) - (baseline - 1) * target
                terms = []
                for p, degree in zip(line, opposite):
                    weight = degree - baseline
                    if p in self.fixed:
                        cap -= weight * self.fixed[p]
                        continue
                    if weight:
                        terms.append(self.cells[p])
                    for _ in range(weight - 1):
                        copy = self.ids.id()
                        terms.append(copy)
                        self.cnf.append([-copy, self.cells[p]])
                        self.cnf.append([copy, -self.cells[p]])
                self.at_most(terms, cap)

    def rectangles(self):
        for rows in combinations(range(ORDER), 4):
            terms = []
            occupied = 0
            for j in range(ORDER):
                positions = [(i, j) for i in rows]
                if any(self.fixed.get(p) == 0 for p in positions):
                    continue
                terms.append([self.cells[p] for p in positions if p in self.cells])
                occupied += not terms[-1]
            terms = [term for term in terms if term]
            capacity = 3 - occupied
            if capacity < 0:
                self.cnf.append([])
                return
            if len(terms) <= capacity:
                continue
            if len(terms) <= 8:
                for illegal in combinations(terms, capacity + 1):
                    self.cnf.append([-v for term in illegal for v in term])
            else:
                indicators = []
                for term in terms:
                    if len(term) == 1:
                        indicators.append(term[0])
                    else:
                        indicator = self.ids.id()
                        self.cnf.append([-v for v in term] + [indicator])
                        indicators.append(indicator)
                self.at_most(indicators, capacity)

    def lexicographic(self, left_line, right_line):
        equal_prefix = None
        for i, (left, right) in enumerate(zip(left_line, right_line)):
            condition = [] if equal_prefix is None else [-equal_prefix]
            self.cnf.append(condition + [-left, right])
            if i < ORDER - 1:
                next_equal = self.ids.id()
                self.cnf.append(condition + [-left, -right, next_equal])
                self.cnf.append(condition + [left, right, next_equal])
                equal_prefix = next_equal

    def sort_free_columns(self, first):
        """Constrain freely interchangeable columns to ascending lexicographic order."""
        for j in range(first + 1, ORDER):
            self.lexicographic([self.cells[i, j - 1] for i in range(ORDER)],
                               [self.cells[i, j] for i in range(ORDER)])

    def sort_margins(self, row_degrees, column_degrees):
        """An orbit-minimal matrix is ordered in each equal-degree class."""
        lines = [[self.cells[i, j] for j in range(ORDER)] for i in range(ORDER)]
        for matrix, degrees in ((lines, row_degrees), (list(zip(*lines)), column_degrees)):
            for i in range(1, ORDER):
                if degrees[i - 1] == degrees[i]:
                    self.lexicographic(matrix[i - 1], matrix[i])

    def unpack(self, model):
        positive = {literal for literal in model if literal > 0}
        return [[self.fixed.get((i, j), int(self.cells.get((i, j)) in positive))
                 for j in range(ORDER)] for i in range(ORDER)]

    def matrix(self, model, target, reference, max_rectangles):
        rows = self.unpack(model)
        weight = sum(map(sum, rows))
        if weight < target:
            raise ValueError("insufficient model weight")
        removable = list(self.cells)
        if reference is not None:
            removable.sort(key=lambda p: reference[p[0]][p[1]])
        for i, j in removable:
            if weight == target:
                break
            if rows[i][j]:
                rows[i][j] = 0
                weight -= 1
        if weight != target:
            raise ValueError("cannot reduce model to target weight while preserving fixed entries")
        if sum(1 for _ in forbidden(rows)) > max_rectangles:
            raise ValueError("too many forbidden rectangles in SAT model")
        return "".join("".join(map(str, row)) + "\n" for row in rows)



def forbidden(rows):
    masks = [sum(value << j for j, value in enumerate(row)) for row in rows]
    for a, b, c, d in combinations(range(ORDER), 4):
        common = masks[a] & masks[b] & masks[c] & masks[d]
        if common.bit_count() >= 4:
            for columns in combinations([j for j in range(ORDER) if common >> j & 1], 4):
                yield (a, b, c, d), columns


def search_with_conflicts(solver, encoding, limit, budget):
    """Introduce one error literal for each rectangle discovered in a model."""
    counters = None
    top_id = encoding.ids.top
    known = set()
    try:
        while True:
            left = budget - solver.accum_stats()["conflicts"]
            if left <= 0:
                return None
            assumptions = []
            if counters is not None and len(counters.rhs) > limit:
                assumptions = [-counters.rhs[limit]]
            solver.conf_budget(left)
            status = solver.solve_limited(assumptions=assumptions)
            if status is not True:
                return status
            rectangles = list(forbidden(encoding.unpack(solver.get_model())))
            if len(rectangles) <= limit:
                return True
            added = []
            for rectangle in rectangles:
                if rectangle in known:
                    continue
                known.add(rectangle)
                top_id += 1
                added.append(top_id)
                positions = product(*rectangle)
                solver.add_clause([-encoding.cells[p] for p in positions
                                   if p in encoding.cells] + [top_id])
            if not added:
                raise RuntimeError("violations in the SAT model exceed the totalizer bound")
            if counters is None:
                counters = ITotalizer(lits=added, ubound=limit, top_id=top_id)
                solver.append_formula(counters.cnf.clauses)
            else:
                counters.extend(lits=added, ubound=limit, top_id=top_id)
                if counters.nof_new:
                    solver.append_formula(counters.cnf.clauses[-counters.nof_new:])
            top_id = counters.top_id
    finally:
        if counters is not None:
            counters.delete()


def near_regular(k):
    return [10] * (k + 1) + [11] * (17 - 2 * k) + [12] * k


def load_cap(degree):
    caps = (0, 17, 34, 51, 53, 61, 71, 81, 90, 96, 103, 110)
    return caps[degree] if degree < 12 else 9 * degree + 11

def indices(value):
    cells = {int(v) for v in value.split(",")}
    if any(not 0 <= i < ORDER for i in cells):
        raise argparse.ArgumentTypeError("indices must lie between 0 and 17")
    return cells


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--core", type=Path, help="17 ten-bit row masks")
    source.add_argument("--near", type=Path, help="binary matrix for phases and deletions")
    source.add_argument("--regular-defects", nargs=2, type=int, choices=range(9),
                        metavar=("ROW_TWELVES", "COLUMN_TWELVES"),
                        help="exact profiles with degrees ten through twelve")
    source.add_argument("--profile", nargs=2, metavar=("PAIRS_TSV", "INDEX"),
                        help="exact degree sequences at a zero-based index")
    parser.add_argument("--free-rows", type=indices)
    parser.add_argument("--free-columns", type=indices)
    parser.add_argument("--deletions", type=int)
    parser.add_argument("--preserve-margins", action="store_true")
    parser.add_argument("--target", type=int, default=WEIGHT)
    parser.add_argument("--max-rectangles", type=int, default=0,
                        help="limit instead of forbidding all rectangles")
    parser.add_argument("--conflicts", type=int, default=100_000)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if not 1 <= args.target <= ORDER**2 or args.conflicts < 1 or args.max_rectangles < 0:
        parser.error("invalid target or conflict budget")
    if args.near is None and (args.free_rows or args.free_columns
                              or args.deletions is not None or args.preserve_margins):
        parser.error("repair options require --near")

    reference = read_matrix(args.near) if args.near else None
    fixed = fixed_core(args.core) if args.core else {}
    if args.free_rows or args.free_columns:
        fixed = {(i, j): reference[i][j] for i, j in product(range(ORDER), repeat=2)
                 if i not in (args.free_rows or ()) and j not in (args.free_columns or ())}
    encoding = Encoding(fixed, args.target)
    if args.deletions is not None:
        encoding.at_most([-v for (i, j), v in encoding.cells.items() if reference[i][j]], args.deletions)
    if args.preserve_margins:
        if sum(map(sum, reference)) != args.target:
            parser.error("the reference weight must equal the target when preserving margins")
        columns = [sum(column) for column in zip(*reference)]
        encoding.set_margins(list(map(sum, reference)), columns)
    if args.regular_defects is not None or args.profile:
        if args.target != WEIGHT or args.max_rectangles:
            parser.error("the degree profiles require a weight-197 rectangle-free square")
        if args.profile:
            path, index_text = args.profile
            pairs = Path(path).read_text().splitlines()
            index = int(index_text)
            if not 0 <= index < len(pairs):
                parser.error("profile index outside table")
            profile = [sorted(map(int, part.split())) for part in pairs[index].split("\t")]
            if len(profile) != 2 or any(
                len(side) != ORDER or sum(side) != WEIGHT
                or any(not 7 <= degree <= 15 for degree in side) for side in profile
            ):
                parser.error("invalid weight-197 profile")
            row_degrees, column_degrees = profile
        else:
            row_degrees, column_degrees = map(near_regular, args.regular_defects)
        encoding.set_margins(row_degrees, column_degrees, use_load_bounds=True)
        encoding.sort_margins(row_degrees, column_degrees)
    if args.max_rectangles:
        encoding.at_most(list(encoding.cells.values()), args.target - sum(fixed.values()))
    else:
        encoding.rectangles()
    if args.core:
        encoding.sort_free_columns(10)
    with Solver(name=args.solver, bootstrap_with=encoding.cnf) as solver:
        if reference:
            solver.set_phases([v if reference[i][j] else -v for (i, j), v in encoding.cells.items()])
        if args.max_rectangles:
            result = search_with_conflicts(solver, encoding, args.max_rectangles, args.conflicts)
        else:
            solver.conf_budget(args.conflicts)
            result = solver.solve_limited()
        print("sat" if result else "unsat" if result is False else "unknown",
              len(encoding.cnf.clauses), solver.accum_stats(), flush=True)
        if result:
            args.out.write_text(encoding.matrix(solver.get_model(), args.target, reference, args.max_rectangles))


if __name__ == "__main__":
    main()
