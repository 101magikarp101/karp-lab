"""Necessary degree-profile constraints for a 197-one square."""

import argparse
from collections import Counter, deque
from pathlib import Path
from itertools import accumulate

ORDER = 18
WEIGHT = 197
SLACK = 26
CAP = (0, 17, 34, 51, 53, 61, 71, 81, 90, 96, 103, 110) + tuple(
    9 * d + 11 for d in range(12, 19)
)
COST = tuple(d * (d - 14) + 143 - CAP[d] for d in range(19))


def profiles(prefix=(), remaining=ORDER, weight=WEIGHT, slack=SLACK):
    if not remaining:
        if not weight:
            yield prefix
        return
    lower = prefix[-1] if prefix else 7
    for degree in range(lower, min(15, weight // remaining) + 1):
        if COST[degree] <= slack and weight - degree <= 15 * (remaining - 1):
            yield from profiles(prefix + (degree,), remaining - 1, weight - degree,
                                slack - COST[degree])


def caps(profile):
    # Select neighbours in decreasing degree order. Every selected
    # prefix of a given size must satisfy its neighbourhood load cap.
    sums = [1] + [0] * ORDER
    for degree in reversed(profile):
        for d in range(ORDER, 0, -1):
            sums[d] |= (sums[d - 1] << (degree - 1)) & ((1 << (CAP[d] + 1)) - 1)
    return [mask.bit_length() - 1 for mask in sums]


def multiplicity_caps(profile):
    """Largest attainable load for each neighbour count in one degree class."""
    groups = Counter(profile)
    masks = [(1 << (cap + 1)) - 1 for cap in CAP]
    result = {}
    for group, count in groups.items():
        sums = [[0] * (count + 1) for _ in range(ORDER + 1)]
        sums[0][0] = 1
        processed = used_group = 0
        for degree in reversed(profile):
            member = degree == group
            for size in range(processed + 1, 0, -1):
                for used in range(used_group + 1):
                    sums[size][used + member] |= (sums[size - 1][used] << (degree - 1)) & masks[size]
            processed += 1
            used_group += member
        result[group] = [[total.bit_length() - 1 for total in row] for row in sums]
    return result


def multiplicity_bounds(caps_by_group, degrees, max_load, residual):
    result = {}
    for degree in degrees:
        lower = max_load[degree] - residual
        by_group = {}
        for group, by_degree in caps_by_group.items():
            feasible = [used for used, load in enumerate(by_degree[degree])
                        if load >= 0 and load >= lower]
            by_group[group] = (min(feasible), max(feasible)) if feasible else (1, 0)
        result[degree] = by_group
    return result


def class_flow(a, b, bounds_a, bounds_b):
    """Check the aggregate edge counts between degree classes by max flow."""
    types_a, types_b = sorted(a), sorted(b)
    n, m = len(a), len(b)
    source, sink = n + m, n + m + 1
    size = sink + 1
    capacity = [[0] * size for _ in range(size)]
    row_remaining = [d * a[d] for d in types_a]
    col_remaining = [d * b[d] for d in types_b]
    for i, d in enumerate(types_a):
        for j, e in enumerate(types_b):
            lo_a, hi_a = bounds_b[d][e]
            lo_b, hi_b = bounds_a[e][d]
            low = max(a[d] * lo_a, b[e] * lo_b)
            high = min(a[d] * hi_a, b[e] * hi_b)
            if low > high:
                return False
            row_remaining[i] -= low
            col_remaining[j] -= low
            capacity[i][n + j] = high - low
    if min(row_remaining + col_remaining) < 0:
        return False
    for i, rest in enumerate(row_remaining):
        capacity[source][i] = rest
    for j, rest in enumerate(col_remaining):
        capacity[n + j][sink] = rest
    demand = sum(row_remaining)
    while demand:
        queue = deque([source])
        parent = [-1] * size
        parent[source] = source
        while queue and parent[sink] == -1:
            vertex = queue.popleft()
            for nxt, residual in enumerate(capacity[vertex]):
                if residual and parent[nxt] == -1:
                    parent[nxt] = vertex
                    queue.append(nxt)
        if parent[sink] == -1:
            return False
        amount = demand
        vertex = sink
        while vertex != source:
            previous = parent[vertex]
            amount = min(amount, capacity[previous][vertex])
            vertex = previous
        demand -= amount
        vertex = sink
        while vertex != source:
            previous = parent[vertex]
            capacity[previous][vertex] -= amount
            capacity[vertex][previous] += amount
            vertex = previous
    return True


def summarize(profile):
    cap = caps(profile)
    charge = tuple(d * (d - 14) + 143 - cap[d] if cap[d] >= 0 else 1000 for d in range(19))
    gale_left = tuple(accumulate(reversed(profile)))
    gale_right = tuple(sum(min(i, d) for d in profile) for i in range(1, ORDER + 1))
    moment = sum(d * (d - 1) for d in profile)
    return (profile, gale_left, gale_right, charge, sum(COST[d] for d in profile),
            Counter(profile), moment, cap)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=Path, help="write surviving profile pairs")
    args = parser.parse_args()
    all_profiles = list(profiles())
    summary = [summarize(p) for p in all_profiles]
    flow_caps = [multiplicity_caps(p) for p in all_profiles]
    counters = Counter()
    basic = sided = flow = 0
    kept = set()
    selected = []
    for i, (p, left, _, cp, hp, pa, moment_a, cap_a) in enumerate(summary):
        for j in range(i, len(summary)):
            q, _, right, cq, hq, qa, moment_b, cap_b = summary[j]
            if hp + hq > SLACK or any(a > b for a, b in zip(left, right)):
                continue
            cost_a = sum(cq[d] for d in p)
            cost_b = sum(cp[d] for d in q)
            if cost_a + cost_b > SLACK:
                continue
            basic += 1
            residual_a = 13 + moment_a - moment_b - cost_a
            residual_b = 13 + moment_b - moment_a - cost_b
            if min(residual_a, residual_b) < 0:
                continue
            sided += 1
            bounds_a = multiplicity_bounds(flow_caps[i], qa, cap_a, residual_b)
            bounds_b = multiplicity_bounds(flow_caps[j], pa, cap_b, residual_a)
            if not class_flow(pa, qa, bounds_a, bounds_b):
                continue
            flow += 1
            kept.update((i, j))
            if args.pairs:
                selected.append(" ".join(map(str, p)) + "\t" + " ".join(map(str, q)) + "\n")
            counters[min(p[0], q[0]), max(p[-1], q[-1])] += 1
    if args.pairs:
        args.pairs.write_text("".join(selected))
    print("initial_profiles", len(all_profiles))
    print("local_profile_pairs", basic)
    print("side_slack_pairs", sided)
    print("flow_profile_pairs", flow)
    print("profiles_in_flow_pairs", len(kept))
    print("minimum\tmaximum\tpairs")
    for (low, high), count in sorted(counters.items()):
        print(low, high, count, sep="\t")


if __name__ == "__main__":
    main()
