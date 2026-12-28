"""Degree-profile counts for a 60-mark corner in a degree-12 load-119 core."""
import argparse
from math import comb
from itertools import combinations_with_replacement


def profiles(size, limit, lower, upper, triple_budget):
    for d in combinations_with_replacement(range(lower, upper + 1), size):
        weight = sum(d)
        if weight >= limit and sum(comb(x, 3) for x in d) <= triple_budget:
            yield weight, d


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profiles", type=int, choices=(9, 10, 11))
    parser.add_argument("--local", action="store_true",
                        help="apply the one-line triple bound")
    parser.add_argument("--mutual", action="store_true",
                        help="both endpoints have degree twelve and maximum-eight cores")
    args = parser.parse_args()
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
            return True
        for weight in sorted(set(w for w, _ in rows) & set(w for w, _ in columns)):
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
