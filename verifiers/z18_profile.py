"""Integer reductions for the 18 by 18 upper bound. Python 3.10+."""
from functools import cache
from math import comb


def profiles(n, w, high):
    if n == 0:
        if not w:
            yield ()
        return
    for d in range(min(high, w), (w - 1) // n, -1):
        for p in profiles(n - 1, w - d, d):
            yield (d,) + p


def balanced(n, w, k):
    q, r = divmod(w, n)
    return (n-r)*comb(q, k) + r*comb(q+1, k)


@cache
def cap(n, d):
    # n >= 5 sets on d points with pairwise intersections at most 3.
    if d <= 4:
        return n*d
    special = {5: 3*n+5, 6: 4*n+1, 7: 4*n+3, 8: 4*n+8, 9: 5*n+3}
    return min(special.get(d, n*d), max(w for w in range(n*d+1)
               if balanced(d, w, 2) <= 3*comb(n, 2)))


def survivors(m, b, w):
    result = []
    count = 0
    for p in profiles(m, w, b):
        count += 1
        if all(sum(cap(n-1, d) for d in p[:n]) >= 2*balanced(b, sum(p[:n]), 2)
               for n in range(6, m+1)):
            result.append(p)
    print(m, b, w, count, 'profiles, survivors', result)
    return result


if __name__ == '__main__':
    assert __debug__
    assert not survivors(17, 10, 109)
    assert survivors(13, 11, 90) == [(8,)*a + (7,)*(12-2*a) + (6,)*(1+a)
                                     for a in (3, 1, 0)]
    # The separate row searches exclude these three. Propagate 89.
    rect = [89]
    for m in range(13, 17):
        rect.append(rect[-1]*(m+1)//m)
    L = [max(w for w in range(17*d+1) if balanced(17, w, 4) <= 2*comb(d, 4))
         for d in range(10)]
    L += [108, rect[-1], (rect[-2]*12//11)*17//16]
    for d in range(13, 19):
        L.append(L[-1]*d//(d-1))
    print('11 columns', rect, 'link caps', L)
    assert all(2*(d*(d-1)-v) >= 27*d-306 for d, v in enumerate(L))
    assert 27*204 == 306*18
    assert [d for d,v in enumerate(L) if 2*(d*(d-1)-v)==27*d-306] == [10,12]
    # Every column degree even implies every row load is even.
    assert L[12]%2 and 10*18<204
