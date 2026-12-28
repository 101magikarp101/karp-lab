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


def middle_weights(k):
    counts = (k, 18 - 2 * k, k)
    options = [class_totals(counts, d, h, n)
               for d, h, n in zip((10, 11, 12), (3, 0, -1), counts)]
    weights = set()
    for matrix in product(*options):
        transpose = zip(*matrix)
        if all(column in allowed for column, allowed in zip(transpose, options)):
            weights.add(matrix[1][1])
    return sorted(weights)


if __name__ == "__main__":
    weights = [middle_weights(k) for k in range(10)]
    surviving = [k for k, values in enumerate(weights) if values]
    if surviving != [0, 3, 4, 5, 6, 7]:
        raise SystemExit(f"unexpected survivors {surviving}")
    print(f"PASS degree-class totals, surviving k = {surviving}")
    for k in surviving:
        print(k, weights[k])
