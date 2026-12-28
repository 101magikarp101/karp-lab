"""Degree-profile counts for a 60-mark corner in a degree-12 load-119 core."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb


def profiles(size, limit, lower, upper, triple_budget):
    for d in combinations_with_replacement(range(lower, upper + 1), size):
        weight = sum(d)
        if weight >= limit and sum(comb(x, 3) for x in d) <= triple_budget:
            yield weight, d



@lru_cache(maxsize=8192)
def incidence_feasible(rows, columns):
    """Test how many rows of each degree can meet each column."""
    groups = sorted(Counter(rows).items())
    targets = [degree * count for degree, count in groups]
    frequencies = Counter(columns)
    width = len(columns) - 1
    patterns = {}
    for degree in frequencies:
        allowed = []
        for counts in product(*(range(count + 1) for _, count in groups)):
            if sum(counts) != degree:
                continue
            # Removing the selected column, each pair of other columns
            # meets in at most two of these rows.
            pairs = sum(comb(r - 1, 2) * count for (r, _), count in zip(groups, counts))
            if pairs > 2 * comb(width, 2):
                continue
            # Each triple of selected rows lies in at most one other
            # column. Balancing the other column sizes minimizes use.
            total = sum((r - 1) * count for (r, _), count in zip(groups, counts))
            q, remainder = divmod(total, width)
            triples = (width - remainder) * comb(q, 3) + remainder * comb(q + 1, 3)
            if triples <= comb(degree, 3):
                allowed.append(counts)
        if not allowed:
            return False
        patterns[degree] = allowed

    # Bounds for a set of degree groups also give bounds for its
    # complement, since the total number of incidences is fixed.
    for length in range(1, len(groups) // 2 + 1):
        for subset in combinations(range(len(groups)), length):
            required = sum(targets[j] for j in subset)
            lower = upper = 0
            for degree, frequency in frequencies.items():
                counts = [sum(row[j] for j in subset) for row in patterns[degree]]
                lower += frequency * min(counts)
                upper += frequency * max(counts)
            if not lower <= required <= upper:
                return False
    return True

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profiles", type=int, choices=(9, 10, 11))
    parser.add_argument("--local", action="store_true",
                        help="apply the one-line triple bound")
    parser.add_argument("--weight", type=int, help="generate one corner weight")
    parser.add_argument("--mutual", action="store_true",
                        help="both endpoints have degree twelve and maximum-eight cores")
    parser.add_argument("--incidence", action="store_true",
                        help="screen mutual profiles by incidence bounds on degree groups")
    parser.add_argument("--orient", action="store_true",
                        help="retain one orientation of each mutual profile")
    args = parser.parse_args()
    if (args.incidence or args.orient) and not args.mutual:
        parser.error("--incidence and --orient require --mutual")
    if args.mutual and args.profiles not in (None, 11):
        parser.error("--mutual applies to height eleven")
    for height in (9, 10, 11):
        if (args.profiles and height != args.profiles) or (args.mutual and height != 11):
            continue
        minimum = 63 if args.mutual else 60
        rows = list(profiles(height, minimum, 3, 7, 2 * comb(11, 3)))
        column_cap = 7 if args.mutual else height
        columns = list(profiles(11, minimum, height - 8, column_cap, 2 * comb(height, 3)))
        def local(degrees, opposite):
            for d in set(degrees):
                total = sum(opposite[:d]) - d
                q, remainder = divmod(total, len(degrees) - 1)
                bound = ((len(degrees) - 1 - remainder) * comb(q, 3)
                         + remainder * comb(q + 1, 3))
                if bound > comb(d, 3):
                    return False
            return True

        def selected_column_bound(row, column):
            # Choose t incident rows of a largest column and remove
            # that column. Each remaining column pair meets at most
            # two of the chosen rows.
            width = len(column) - 1
            limit = 2 * comb(width, 2)
            for t in range(1, max(column) + 1):
                total = sum(row[:t]) - t
                low, high_count = divmod(total, t)
                low_count = t - high_count
                demand = low_count * comb(low, 2) + high_count * comb(low + 1, 2)
                if demand > limit:
                    return False
                if demand != limit or low < 2:
                    continue
                # Equality fixes all line-pair counts at two and
                # the row degrees at low and low+1.
                options = [(a, b)
                           for a in range(low_count + 1)
                           for b in range(high_count + 1)
                           if (low-1)*a + low*b == 2*(width-1)]
                if not options:
                    return False
                if any(not width * min(option[j] for option in options) <= total_j
                           <= width * max(option[j] for option in options)
                       for j, total_j in enumerate((low_count*low, high_count*(low+1)))):
                    return False
            return True

        def feasible(row, column):
            if args.orient and row[::-1] < column[::-1]:
                return False
            if args.local and (
                not local(row, column) or not local(column, row)
                or not selected_column_bound(row, column)
                or not selected_column_bound(column, row)
            ):
                return False
            row = row[::-1]
            running = 0
            for i, x in enumerate(row, 1):
                running += x
                if running > sum(min(i, d) for d in column):
                    return False
            return not args.incidence or (
                incidence_feasible(row, column) and incidence_feasible(column, row)
            )
        for weight in sorted(set(w for w, _ in rows) & set(w for w, _ in columns)):
            if args.weight is not None and weight != args.weight:
                continue
            r = [p for w, p in rows if w == weight]
            c = [p for w, p in columns if w == weight]
            if args.profiles:
                for a in r:
                    for b in c:
                        if feasible(a, b):
                            print(*a[::-1], *b[::-1])
            else:
                print(height, weight, len(r), len(c), sum(feasible(x, y) for x in r for y in c))


if __name__ == "__main__":
    main()
