"""All benchmark automorphisms and dualities by Gram backtracking."""
from collections import Counter
from pathlib import Path

A = Path('problems/benchmarks/z18_4_196.txt').read_text().split()
I = range(18)


def gram(rows):
    return [[sum(a == b == '1' for a, b in zip(r, s))
             for s in rows] for r in rows]


def maps(rows):
    g, h = gram(A), gram(rows)
    options = [[j for j in I if sorted(h[j]) == sorted(g[i])] for i in I]
    order = sorted(I, key=lambda i: len(options[i]))
    p = {}
    columns = list(zip(*A))
    assert len(set(columns)) == 18

    def visit():
        if len(p) == 18:
            target = list(zip(*(rows[p[i]] for i in I)))
            if set(columns) == set(target):
                yield tuple(map(p.get, I)), tuple(map(target.index, columns))
            return
        i = order[len(p)]
        for j in options[i]:
            if j not in p.values() and all(g[i][k] == h[j][p[k]] for k in p):
                p[i] = j
                yield from visit()
                del p[i]
    yield from visit()


def cycles(p):
    left = set(I)
    result = []
    while left:
        i = min(left)
        c = []
        while i in left:
            left.remove(i)
            c.append(i)
            i = p[i]
        result.append(tuple(c))
    return result


if __name__ == '__main__':
    group = list(maps(A))
    dual = list(maps(list(zip(*A))))
    print('group', len(group), 'dual', len(dual))
    print('cycle types', Counter(tuple(sorted(map(len, cycles(p)))) for p, q in group))
    print('polarities', sum(all(q[p[i]] == i for i in I) for p, q in dual))
    for side in (0, 1):
        orbits = sorted({tuple(sorted({a[side][i] for a in group})) for i in I})
        print('orbits', orbits)
    for p, q in group:
        print([c for c in cycles(p) if len(c)>1], [c for c in cycles(q) if len(c)>1])
