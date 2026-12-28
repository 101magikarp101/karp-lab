"""Conditional on both square-11 and restore-9 exclusions. No 10 search needed."""
L = [0,17,34,51,53,61,71,81,90,96,105,112,121,131,141,151,161,171,181]
h = [d*(d-1)-cap-13*d+145 for d,cap in enumerate(L)]


def profiles(prefix=(), weight=200, budget=20):
    n = 18-len(prefix)
    if not n:
        if weight == 0:
            yield prefix
        return
    for d in range(prefix[-1] if prefix else 0, min(18,weight//n)+1):
        if h[d] <= budget:
            yield from profiles(prefix+(d,), weight-d, budget-h[d])


def summarize(a):
    # Charge one load deficit at 10..13, then refund possible equalities.
    cost = sum(h[d]+(10 <= d <= 13) for d in a)
    allow10 = sum(a[-10:]) >= 115 and any(d%2 for d in a)
    elevens = a.count(11)
    limit = 0 if elevens < 11 or 12 not in a else (3 if elevens <= 13 else 18)
    return cost, a.count(10), a.count(12)+a.count(13), allow10, limit


def charge(a,b):
    cost, tens, high, _, _ = a
    return cost - tens*b[3] - min(high,b[4])


p = list(map(summarize,profiles()))
minimum = min(charge(a,b)+charge(b,a) for a in p for b in p)
print(len(p), 'profiles, minimum slack', minimum)
if (len(p),minimum) != (1007,22):
    raise RuntimeError('unexpected profile result')
