"""Check the degree-198 load equations at the level of class totals."""
from itertools import product


def class_totals(counts, degree, imbalance, multiplicity):
    choices = []
    for neighbours in product(*(range(n + 1) for n in counts)):
        low, _, high = neighbours
        if sum(neighbours) == degree and high - low == imbalance:
            choices.append(neighbours)
    totals = {(0, 0, 0)}
    for _ in range(multiplicity):
        totals = {tuple(a + b for a, b in zip(total, choice))
                  for total in totals for choice in choices}
    return totals


def feasible(k):
    counts = (k, 18 - 2 * k, k)
    options = [class_totals(counts, d, h, n)
               for d, h, n in zip((10, 11, 12), (3, 0, -1), counts)]
    for matrix in product(*options):
        transpose = zip(*matrix)
        if all(column in allowed for column, allowed in zip(transpose, options)):
            return True
    return False


if __name__ == "__main__":
    surviving = [k for k in range(10) if feasible(k)]
    if surviving != [0, 3, 4, 5, 6, 7]:
        raise SystemExit(f"unexpected survivors {surviving}")
    print(f"PASS degree-class totals, surviving k = {surviving}")
