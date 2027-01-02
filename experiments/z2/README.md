# Upper bounds for z(n;2), one better than those submitted to Leaps in Bounds

Target (2 January 2027): one less than the bounds of
[#1335](https://github.com/daniel-munro/leaps-in-bounds/pull/1335): 33 ≤ 197, 34 ≤ 204, 36 ≤ 222, 37 ≤ 231, 38 ≤ 241,
39 ≤ 252, 40 ≤ 263. Only kernel proofs are submitted, no attested ones.
Papers: Gan, hexagonmath.org/2612.11180v1 (34, 35); Liu, hexagonmath.org/2612.02309v1 (claims z(33;2) = 195, uses the
Afzaly-McKay table, and is the source of the grid below); Davies, hexagonmath.org/2612.04024v1.

## Order 33, weight 198 (numerical evidence, NOT yet a proof)

1. Linear programs over line types. With classes of degree ≤5, 6, ≥7, 6 of 40,470 pairs of class sizes are feasible
   (`classes.py 33 198 6,7`). Splitting at 8 as well leaves only: all degrees are 6 (`reduce33.py`).
   Floating point, no certificates yet.
2. All degrees 6: each row misses exactly two others. Take rows r1, r2 that miss each other. Their columns form a 6 x 6
   grid and every row that meets both is one cell. Case T: some third row misses both (30 cells). Otherwise 29 cells,
   and the two columns with only four cells cross in a hole (A) or in a cell (B). Each of the other 21 columns picks at
   most one cell per grid row and grid column, two columns share at most one cell, each cell is used exactly 4 times.
3. Exhaustive search by grid rows finds nothing (`rows.cpp`, `mask.cpp`: two ways to fill a row, same counts of states):
   T 36, 131120, 3528, 0; A and B 37, 141104, 4152, 0. CP-SAT (`cp.py`) did not decide a case in 80 s.

## Other orders (floating point, `refine.py`)

Pairs of degree sequences that survive at the weight to exclude: 40 at 264: 3; 39 at 253: 5; 36 at 223, 34 at 205,
38 at 242, 37 at 232: not finished. 34 at 206, 35 at 215: none, which agrees with the known bounds.
