# Cheaper reduction for z(18;4): bounds 200, 199 and below

**Idea.** For any antisymmetric G(d,c) and any mu, the 36 line scores
S(line) = sum over its ones of G(d, c) + mu (d - W/18) add up to zero, where d is
the degree of the line and c the degree of the crossing line. So some line has
S <= 0. The old reduction used only G = d - c. A linear program now picks G so
that few local cases need excluding. Counts below are complete native runs unless marked est.

Write k@w for a 17 by k core of weight w with no 3 by 4 block.

| target | W | local claims that suffice | search nodes | cores |
|---|---|---|---|---|
| 200 | 201 | no 11@112 with outside >= 201-d-112 (d <= 13), no 10@107, 9 wide <= 97 | 1.2e5 + 2.6e4 | 2,636 |
| 199 | 200 | same with 11@111 (d <= 14), no 10@107 | 4.6e7 | 638,700 |
| 198 | 199 | 11@111 and no 10@105 | 4.6e7 + about 1.5e8 (est.) | |

**200 is proved in the Lean kernel** ([Main200.lean](../../../lean/leaps/kernel/Main200.lean)).

Width 12 never needs its own search. 11@113 is empty (194 nodes).

| File | Purpose |
|---|---|
| `edge_lp.py`, `edge2.py` | cutting-plane LP for G over all degree profiles (floating point) |
| `cert_lp.py` | counting caps, and a weaker one-multiplier certificate that fails |
| `enum.cpp` | census by row pattern, heavy rows up to isomorphism by hash |
| `canon.cpp` | search by lexicographically minimal prefixes, same class counts as `enum.cpp` |
| `leafstat.cpp` | extra four-row sets needed to exclude each core |
| `sym.cpp` | orbit branching for width 10 |
| `mirror.cpp` | native copy of the kernel search, steps per depth. `PK=n` applies the outside rule with n picks to partial cores |
| `greedy.cpp` | exact simulation of the leaf rule on a list of cores |
| `make_weights.py`, `check_weights.py` | integer weights G, and an exact check of all degree profiles |
| `weights-201.json`, `weights-200.json` | the weights for bounds 200 and 199 |
| `table.py` | writes the weights as Lean lists |

`mirror.cpp 11 112 1` gives 91,590 steps and 2,636 cores, in agreement with the
two earlier programs. `greedy.cpp` needs at most 4 picks on those cores. The
bound allows 5.
