"""Write the weight table of a reduction as Lean lists. Usage: table.py weights-201.json 201 > Weights200.lean
g[d][c] = 18 G[d][c] + off, mn = running minimum, cap[d][k] = largest load of k crossing lines."""
import json, sys
D = json.load(open(sys.argv[1])); name = sys.argv[2]
G, W, m = D['G'], D['W'], -D['mu']
CAP = {1: 17, 2: 34, 3: 51, 4: 53, 5: 61, 6: 71, 7: 81, 8: 90, 9: 97}
off = max(0, -18 * min(min(r) for r in G))
g = [[18 * v + off for v in r] for r in G]
mn = [[min(r[:c + 1]) for c in range(19)] for r in g]
def cap(d, k):
    if k == 0: return 0
    if k <= 9: return CAP[k] + k
    if k == 10: return D['t10'] + 9
    if k == 11 and d <= D['dm']: return D['t11'] + 10
    return 18 * k
c = [[cap(d, k) for k in range(19)] for d in range(19)]
fmt = lambda t: '[' + ',\n  '.join('[' + ','.join(map(str, r)) + ']' for r in t) + ']'
print(f'/-! Weights for excluding weight {W}. Written by experiments/z18/kernel-200/table.py. -/')
print(f'namespace Karp.W{name}\ndef off : Nat := {off}\ndef m : Nat := {m}')
for n, t in (('g', g), ('mn', mn), ('cap', c)): print(f'def {n} : List (List Nat) := {fmt(t)}')
print(f'end Karp.W{name}')
