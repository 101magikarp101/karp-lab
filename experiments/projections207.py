"""Count distinct full rows on the 103 reflection pairs at order 207."""

from collections import Counter
from math import gcd
import sys

from library207 import read


def main():
    # Units u and -u act identically on sites {x, -x}.
    units = [u for u in range(1, 104) if gcd(u, 207) == 1]
    bits = [[1 << min(u * x % 207, -u * x % 207) for x in range(104)]
            for u in units]
    keys = set()
    visits = Counter()
    for base in read(sys.stdin):
        eligible = 0
        for t in range(207):
            sites = {min((x + t) % 207, (-x - t) % 207) for x in base}
            if len(sites) != 13 or 0 in sites:
                continue
            eligible += 1
            # A full orbit and a new minimum rule out collisions both
            # within this translation and with every earlier translation.
            images = {sum(scale[x] for x in sites) for scale in bits}
            key = min(images)
            if len(images) != 66 or key in keys:
                raise ValueError(f"repeated projection at {base} + {t}")
            keys.add(key)
            visits.update(gcd(x, 207) for x in sites)
        if eligible != 116:
            raise ValueError(f"expected 116 eligible translations for {base}")

    total = len(keys) * len(units)
    if total != 3_774_408 or sum(visits.values()) * len(units) != 13 * total:
        raise ValueError("unexpected projection count")
    print("Distinct projected rows", total)
    print("gcd\tsites\trows_per_site")
    # The units act transitively on sites with the same gcd.
    sizes = Counter(gcd(x, 207) for x in range(1, 104))
    for d, n in sorted(sizes.items()):
        count, rem = divmod(visits[d] * len(units), n)
        if rem:
            raise ValueError("nonintegral incidence within a scale orbit")
        print(d, n, count, sep="\t")


if __name__ == "__main__":
    main()
