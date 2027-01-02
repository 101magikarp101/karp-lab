# A forced intersection for the 197-one search

This experiment targets the cost of ruling out **one completed core**. It
does not prove that the samples exhaust the cores, or certify the answer
in Lean. The existing Lean 200 proof is unchanged.

## Rule

In an 18 by 18 binary matrix avoiding four rows and four columns of ones,
choose a row of degree k. Its columns on the other 17 rows are the core
of weight w. The m = 18−k outside columns must weigh W = 197−k−w.
A heavy outside column has support y of size at least 11 and value |y|−10.
Heavy columns have total value at least e = W−10m.

1. Discard any y meeting the intersection of three core columns in four rows.
   Join two remaining supports if their intersection meets every core column
   pair in at most three rows. If a vertex has a loop, leave the core
   undecided. Otherwise heavy columns must be distinct and form a clique.
   Its value must reach e using at most m vertices. This relaxes constraints
   involving three or four outside columns.
2. **Branch only on pairs with a large intersection.** First allow a single
   heavy column to meet the target. For n heavy columns with 2 ≤ n ≤ m
   there are at least S = 10n + max(n,e) marks. For row counts rᵢ their
   total pair overlap is Σ binom(rᵢ,2), at least
   L = qS − 17q(q+1)/2 where q = floor(S/17), by balancing.
   Thus some pair meets in at least ceil(L / binom(n,2)) rows.
   For e ≥ 5 and m ≤ 8 this is at least seven. Overlap.lean proves the
   numerical implication given the counts and double-counting identity.
   For smaller e the program lowers the threshold conservatively.
3. Index surviving supports by admissible seven-row sets J. Each J must
   meet every core column pair in at most three rows. Check an edge once,
   using the seven highest bits of its intersection. All other selected
   vertices must be common neighbors. Color those neighbors greedily in
   decreasing value, placing nonadjacent vertices together. A clique takes
   at most one vertex per color. Sum at most m−2 largest color maxima.
   If this is insufficient, reject the edge. Otherwise use exact clique
   search on that neighborhood. The independent Python implementation
   searches the whole graph without using the forced pair lemma.

## Local tests on the M3 Pro, January 1, 2027

| k@w | Samples | Mean graph edges | Mean edges after threshold | Rejected before fallback | Rejected with fallback |
|---|---:|---:|---:|---:|---:|
| 11@110 | 400 | 1,061 | 120 | 400 | 400 |
| 11@109 | 231 | 19,287 | 4,278 | 227 | 231 |
| 10@102 | 400 | 1,941 | 357 | 395 | 400 |
| 10@101 | 141 | 7,947 | 2,451 | 117 | 141 |
| 12@118 | 400 | 1,188 | 96 | 400 | 400 |
| 12@117 | 134 | 23,349 | 3,193 | 134 | 134 |

Both checks rejected every sample and retained all 36 anchored views of the
known 196 construction at target 196. The C++ check took 8.63 CPU seconds
for the 1,706 samples. Counts of edges measure search reduction, not runtime
speedup. A one-pass greedy four-set cover (kernel-sizing/hit.cpp, s=6,
one attempt) rejected 51/400 at 11@110 and 5/400 at 10@102.
A weaker attempt to pack intersections without their endpoints, using pair
and triple conflicts, rejected 384/400 and 0/400 respectively.

The input is **biased and correlated**. From kernel-sizing/split_rows.cpp
at 990987b with three workers, scores.txt, population 512, 45 sweeps,
seeds 341, 89, 17 in that order, trailing arguments 160 14, take the
first 400 distinct ordered row tuples per listed stratum with nonnegative
dot product of saved features and scores, or all if fewer. No unbiased
rate or claim of isomorphism deduplication is intended. Each decompressed
line gives k, target, then 17 decimal row masks. The control uses all rows
in both orientations of kernel-sizing/samples/w196.txt.

### Limits and next experiment

- Batch.lean checks a checksum only. Each 131072-bit Nat indexes every row
  subset. Accumulate subsets covered by at least one, two and three core
  columns, keep sizes ≥4, then propagate upward in 17 shift/OR passes.
  Forcing the indices of chunks of 6, 6 and 5 bits via Nat.rec on Nat.succ
  lets the kernel reuse reduced chunk masks. On the same 120 inputs, two
  runs of Lean 4.36 with -j1 reported 258 and 273 ms type checking for
  both constraint tables combined by XOR. With ordinary lets for these three
  indices the times were 1.68 and 2.03 seconds. Neither timing includes
  graph search or the proof that the tables implement the intended rule.
  At 20 million cores even 2.2 ms/core would cost about 12 CPU hours.
- Deleting the lightest core row and allowing its outside entries freely
  still excluded 27/30, 4/30 and 30/30 at 11@110, 10@102 and 12@118.
  Deleting two excluded 0/90. If **each** of those two rows must miss at
  least two outside columns, the respective counts rise to 30, 26 and 30.
  With three such rows they fall to 5, 0 and 30. This extra restriction
  needs separate justification. In audit.py --partial, j rows are replaced
  by zeros, adding t per missing row to the required outside weight.
  This is a relaxation because each removed row can be filled with ones
  across the outside after its core entries are removed. The sample indices
  are zero-based with i mod 80 < 6 within the concatenated file.
- The next useful benchmark is to **cache those tables for a 16-row prefix**
  and update only the subsets containing the final row. Measure cost including
  common-neighbor coloring on the 10@102 and 11@109 cases. Avoid building
  the whole graph eagerly. Existing work on forced evaluation in Fast.lean
  supplied the Nat.rec pattern. No end-to-end estimate yet supports a
  verified submission at 196.

### Other tests

For the near-regular 197 case on both sides, three sorted anchor rows
give eight Venn regions. A floating-point LP distributes the other 15
rows among patterns of counts on those regions and applies pair, triple
and quadruple column caps by region. At pair/triple caps (7,5) all 114
types survived, at (8,5) all 191, and at (7,4) 73 of 105.

A small exact check does more in the last case. Assume all row and column
triple intersections are at most four. Eight common columns of a row pair
would need at least 71 further marks, against 16·4 = 64. Thus all pair
intersections are at most seven, also by transposition. A degree-11 row
missing the unique degree-10 column exists. Its 17 overlaps sum to 110,
so one is seven. All seven shared columns have degree 11. On the remaining
16 rows they need 63 marks, forcing fifteen distinct four-sets and one
triple. Each pair of points occurs at most five times and each triple at
most twice after the two anchor rows. seven.cpp finds 252 families of
fifteen four-sets, 1,260 choices including the last triple, and **zero**
with all seven residual degrees nine. An independent integer optimization
also gave a maximum of 62 with the degree caps. This only forces a triple
of overlap at least five somewhere in the near-regular case.

An additional edge score using the log counts of legal one-row extensions
in the two transposed views of an occupied cell gave no consistent gain.
Held-out log10 estimated counts for three seed splits changed from
7.25/7.33/7.27 to 7.29/7.34/7.26. These are exploratory fits.

## Replay from this directory

Use C++20, Python with NumPy (SciPy for the optional Venn LP), and Lean 4.36.

```sh
clang++ -O3 -std=c++20 -mcpu=native forced.cpp -o /tmp/karp-forced196
gzip -dc cores.gz | /tmp/karp-forced196 | awk '{n++; f+=($6>0); s+=$8} END{print n,f,s}'
# 1706 33 0
gzip -dc control.gz | /tmp/karp-forced196 | awk '{s+=$8} END{print s}'
# 36
python3 audit.py
python3 audit.py --partial
python3 venn.py
clang++ -O3 -std=c++20 seven.cpp -o /tmp/karp-seven196
/tmp/karp-seven196
# 252 1260 0 0
lean +leanprover/lean4:v4.36.0 -j1 Overlap.lean
lean +leanprover/lean4:v4.36.0 -j1 Batch.lean
```
