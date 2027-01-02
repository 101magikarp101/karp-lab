# Results and provenance

## Summary of solved problems

| Problem | Exact value | Proof PDF | Key certificates / receipts |
|---|---|---|---|
| $M(15)$ (modular Sidon–Ramsey) | **$181$** | [cyclic15.pdf](paper/cyclic/cyclic15.pdf) | [cyclic15.tsv](records/cyclic15.tsv), [Bound181.lean](lean/cyclic/Bound181.lean) |
| $M(16)$ (modular Sidon–Ramsey) | **$209$** | [cyclic16.pdf](paper/cyclic/cyclic16.pdf) | [cyclic16.tsv](records/cyclic16.tsv), [Bound209.lean](lean/cyclic/Bound209.lean) |
| $z(18,18;4,4)$ (balanced Zarankiewicz) | **$196$** | [z18-eq196.pdf](paper/z18/z18-eq196.pdf) | [z18_4_196.txt](problems/benchmarks/z18_4_196.txt), [Exact.lean](lean/z18/Exact.lean), [experiments/z18/](experiments/z18/) |

## Balanced Zarankiewicz $z(18,18;4,4) = 196$ · 31 December 2026

**$z(18,18;4,4) = 196$** — **fully verified in pure Lean 4.24.0** (`Z18Eq196.exact196` and `Z18Eq196.upper_18_4_196` in [lean/z18/Exact.lean](lean/z18/Exact.lean), zero external C++/Metal/Python trust), in addition to the earlier dual C++/Metal computational proof. See [paper/z18/z18-eq196.pdf](paper/z18/z18-eq196.pdf).

### Pure-Lean 4.24.0 verification (`bash lean/z18/verify.sh`)
- **Theorems**: `Z18Eq196.exact196` and `Z18Eq196.upper_18_4_196` ([lean/z18/Exact.lean](lean/z18/Exact.lean)).
- **Axioms**: `[propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]` (zero `sorryAx`, zero custom axioms; native compilation of Lean-emitted C via `lean -c` + `leanc -O3` trusted by `native_decide`).
- **Scope**: End-to-end formalization from `Fin 18 → Fin 18 → Bool` — monotonicity, 196-one lower-bound check (`Z18.benchmark196`), double-counting slack contradiction (`Z18Eq196.lean`), widths 0–8 (`Small.lean`), width 9 (`Width9.lean`), width 10 (`40/40` shards in `Width10.lean` via `Certified10.lean` + `Fast10Sound.lean`), and width 11 (`256/256` shards in `Verified.lean` via `SmallPool` `UInt64`-bitmask DFS in `Pool.lean`/`PoolSound.lean` + hitting-set support generator in `Projected.lean`/`ProjectedSound.lean`, plus `Run10`, `Run11`, `NinePruned`, `Reduction`).
- **Hardware & timing**: Verified on Apple M3 Pro (10 worker processes): ~1.5 min base/soundness proofs, ~14 min for 40/40 Width-10 shards, ~6.5 h active wall time for 256/256 Width-11 shards.
- **Leaps in Bounds**: merged on 2 January 2027 as an *attested* bound ([#1309](https://github.com/daniel-munro/leaps-in-bounds/pull/1309)). The attestation is our own; nobody independent has run the proof. The best *verified* upper bound there is 200.

### Earlier C++/Metal computational cross-checks (30 December 2026)

**Kernel-only bound (1 January 2027): $z(18,18;4,4) \le 200$**, without native evaluation, axioms `[propext, Classical.choice, Quot.sound]` ([Main200.lean](lean/leaps/kernel/Main200.lean)). The Leaps in Bounds checker accepts it locally in 112 s. Merged and verified as [leaps-in-bounds#1294](https://github.com/daniel-munro/leaps-in-bounds/pull/1294). 196 itself still rests on `native_decide`. A kernel proof of 198 was stopped unfinished (see [NEXT_STEPS.md](NEXT_STEPS.md)).

Combining the verified 196-one construction with the exclusion of weight 197:

- **`P(10) ≤ 102`** (`load 103` at `E=197`):
  - Max rows `8, 9, 10`: doubly excluded (`experiments/z18/load103-at197.tsv`).
  - Max row `7`: Solver A (`experiments/z18/load103-tail-mac.tsv`, `52,232/52,232` `complete10` `empty`); independent Verifier B (`build/ver_B_10`, `experiments/z18/load103-verB-complete.txt`, `54,913,847` leaves, `53,611,621` supports, **`41,999/41,999` `complete10` `empty`**).
- **`P(11) ≤ 109`** (`load 110`, `--min-column 8` forced by `P(10) ≤ 102`):
  - Max rows `9, 10, 11`: doubly excluded (`experiments/z18/load110-at197.tsv`).
  - Max row `8`: Solver A (`experiments/z18/load110-d6-complete.tsv`, `148,988,120` tail leaves, sole survivor `4222` `empty`); independent Verifier B (`build/gpu_B_d5`, `experiments/z18/load110-max8-verB-complete.txt`, `407,611,446` leaves, `406,288,845` supports, sole survivor `4222` exact match, **`empty`** via `complete11` and independent Python).
  - Max row `7, pair ≥ 6`: Solver A (`experiments/z18/load110-m7-pair6.txt`, `272,609` leaves, `0` packed); independent Verifier B (`experiments/z18/load110-m7-pair6-verB.txt`, `2,193,196` uncanonicalized raw leaves, `0` packed).
  - Max row `7, pair ≤ 5`: Solver A (`experiments/z18/load110-m7p5-d6-complete.tsv`, `1,730/1,730`, **`1,573,635,266` leaves, `1,568,612,854` supports, `56` survivors**); independent Verifier B (`build/gpu_B_d6`, `experiments/z18/load110-m7p5-verB-complete.txt`, `1,730/1,730`, **`1,573,635,266` leaves, `1,568,612,854` supports, `56` exact-match survivors** — 100% exact parity). All **`56/56`** survivors proved **`empty`** by `complete11` (`experiments/z18/load110-m7p5-d6-survivors-result.tsv`).
- **Degree-profile closure**: Running `verifiers/z18_degree197.py` with `CAP[10]=102, CAP[11]=109` returns **`initial_profiles 740`, `local_profile_pairs 0`, `side_slack_pairs 0`, `flow_profile_pairs 0`**.

## Reproduced constructions · 27 December 2026

Both [unordered sums](verifiers/sums.py) and
[directed displacements](verifiers/differences.cpp) accepted all 180
imported certificates. See the [sources and formats](problems/README.md)
and run `make benchmark`.

| Input | Count | Scope |
|---|---:|---|
| Yang, Appendix A | 154 | Every cyclic order from 1 through 154 with at most 14 colours |
| Roldán-Pensado, Raggi and Garibay | 13 | Interval partitions for 8–20 colours, including [154] with 12 |
| Xiu, Fan and Liang | 13 | Disjoint rulers, including H(9,12)≤115 and H(11,13)≤148 |

These reproductions establish existence only. The $H(9,13)$ row in
Table IV of Xiu et al. reaches 136, one larger than the comparison
value in Table II. The check leaves the shorter length unresolved.

## Upper bound at 181

Two [exhaustive searches at 181](docs/obstruction.md) rule out a 13-set.
Run `make verify15` for the minimum-third search and `make crosscheck181`
for the independent circular-distance search. Either gives the known
upper bound $M(15) \le 181$. The lower bound requires a separate certificate
for every smaller order.

## Fifteen cyclic colours · 27 December 2026

[The colourings for 155–180](records/cyclic15.tsv) extend Yang's first
154 orders. These constructions and the upper bound at 181 establish
**$M(15)=181$**. See the [search parameters](experiments/cyclic15.jsonl),
[draft PDF](paper/cyclic15.pdf) and [LaTeX source](paper/cyclic15.tex).

The 27 December search covered arXiv, DataCite, Crossref, GitHub and
[Yang's Hexagon works](https://hexagonmath.org/users/user_ff1f07bc-561e-4c2d-9ed1-6b9488112b7d).
It located modular calculations through 14 colours and separate interval
results. This comparison makes no claim of priority.

Run `make lean181` to check the [Lean theorem](lean/Bound181.lean)
`Cyclic.firstFailure15` without a size hypothesis. Lean checks the
words for all 180 orders, proves the distance search complete and
evaluates the cases at 181. The [build notes](lean/README.md#checking-order-181)
describe compiler trust and reproduction.

Run `make verify15` for the separate Python and C++ checks, or use the
following commands.

```sh
make
cat problems/benchmarks/yang.tsv records/cyclic15.tsv | build/differences 180 15
python3 -O verifiers/sums.py --through 180 --colours 15 problems/benchmarks/yang.tsv records/cyclic15.tsv
build/prime_obstruction 181 13
```

## Sixteen cyclic colours · 27 December 2026

**$M(16) = 209$.** The [additional words](records/cyclic16.tsv) cover
every cyclic order from 181 through 208. Together with the earlier
certificates for 1–180 and the 14-mark exclusion at 209 below, these
establish **$M(16) = 209$**. See the [draft PDF](paper/cyclic16.pdf) and
[LaTeX source](paper/cyclic16.tex).

The final open order 207 was solved by the
[batched reflection search](docs/cyclic16.md#reusing-the-first-two-pairs)
at seed `8018`, trial `40,035` (`--rare`, batch size 512, 49.001 CPU s
on AVX-512; after 16,315,035 logged batched trials across the campaign).
The partition has fifteen 13-sets and one 12-set and is verified by
unordered sums including doubles (`verifiers/sums.py`), directed
displacements (`build/differences`), and Lean (`Cyclic.through208`).

Run `make verify16` to check all 208 saved colourings by both methods,
`python3 experiments/replay.py 207` to replay seed `8018`, and
`make lean209` to verify `Cyclic.firstFailure16 : FirstFailure 16 209`
in Lean without an external size hypothesis. See the
[construction notes](docs/cyclic16.md) and
[Lean notes](lean/README.md#checking-order-209).

**Every proper subset of the group of order 207 admits sixteen
Sidon colours.** In [this word](records/punctured207.tsv), G occurs
only at zero. The other colours give fourteen 13-sets and two 12-sets,
verified by sums and displacements modulo 207. Translate the hole
to any omitted residue and restrict to the subset. Fifteen colours
cannot cover 206 sites since each class has size at most 13. Thus
each one-site deletion needs exactly sixteen colours. The singleton
makes this a 17-colour certificate for the whole group.
Two [repair checks](docs/cyclic16.md#how-many-full-classes-must-change)
show that a full sixteen-colouring can preserve at most seven of the
fourteen full classes of this word.

[Two affine involutions](docs/cyclic16.md#mixing-two-affine-involutions-at-207)
reduce to a single involution for existence whenever at most three pairs
use the first map, leaving only a balanced four-four split open for two
distinct affine involutions. Two enumerations agree on all 2,384 regions
of size 52, all 17 of size 51, all **57 distinct 78-site regions** (10
for 91, zero for 116, and 50 for reflection, with three common to 91 and
reflection), and all **42 distinct 77-site regions** (5 for 91, zero for
116, and 41 for reflection, with four common to 91 and reflection) up to
scaling. Two independent five-pair solvers
([primary](solvers/fivepairs207.cpp) and
[verifier](verifiers/fivepairs207.cpp)) rule out every completion across
all 171 cases at 78 sites and all 126 cases at 77 sites under all three
multipliers.

For the upper bound, [Gordon, §III, version 3](https://arxiv.org/abs/2408.16721v3)
reports that the moduli admitting a 14-mark ruler are 183 and every
integer from 225 onward. Two independent exhaustive searches in this
repository—the [affine enumerator](experiments/obstructions16.jsonl) and
the [circular-distance verifier](docs/obstruction.md#fourteen-marks-at-207-and-209)
([209 log](experiments/distances209.jsonl),
[207 log](experiments/distances207.jsonl))—now directly confirm that no
14-mark Sidon set exists modulo 209 or modulo 207. At 209 a class
therefore has at most 13 elements, and $16 \cdot 13 = 208$, giving
$M(16) \le 209$ without relying on the published spectrum. Run
`make crosscheck209` and `make crosscheck207` to replay the distance
checks. We make no claim of priority.

### A necessary condition at 207

Any sixteen-class partition at 207 must have
[trivial affine stabilizer](docs/cyclic16.md#a-necessary-asymmetry-at-207).
This excludes symmetry of the entire partition even up to colour
permutation. The paired construction deletes one point and remains a
candidate. Run `make build/invariant207 && build/invariant207` for
the finite part of the argument.

The [partial orbit check](docs/cyclic16.md#partial-orbits-of-eleven-full-rows)
excludes **seven or more** of the eleven images of one full class
under an order-11 affine action. Two searches agree on all 208 cases
using the [independently checked library](docs/obstruction.md#completeness-of-the-13-mark-library-at-207).

If the classes can be paired so that every pair union is invariant
under the same affine involution, [two searches](docs/cyclic16.md#which-involutions-can-preserve-eight-pair-unions)
leave only reflection. The seven pairs of full classes must be
exchanged by the reflection. There are 6,483 possible central supports
up to scaling. This does not require a general solution to have such
a pairing.

Four disjoint groups of three full classes cannot each have union
invariant under an affine map of order three, even allowing different
maps. [Two enumerations](docs/cyclic16.md#four-disjoint-triples-of-full-classes)
also exclude a translation-invariant union of the short class and
three full classes for a shift of order three. The unrestricted
partition question remains open.

## Local obstruction for the 18 by 18 Zarankiewicz benchmark

Any improvement on the [196 matrix](problems/benchmarks/z18_4_196.txt)
must remove at least five of its ones. The [calculation](verifiers/z18_local.js)
and an independent bit-mask enumeration agree on the
[deletion counts](queue/z18.md#exact-local-calculation). This
statement concerns only the specified starting matrix.

### Restart audit

The [C log](queue/z18-C.md) records independent exclusions through
six deletions and seven whole lines on either side, and neutral distance
14. [B](queue/z18-B.md) reports exclusion of prime orders >=5 for
side-preserving symmetries of improvements and uniqueness at 196 for
the benchmark Klein action. These are inherited, scoped results.
The [203 argument](docs/z18.md) awaits a second implementation.

### Global upper bound, independently enumerated

**196 ≤ z(18,18;4,4) ≤ 200**. [Proof, source comparison and
reproduction](docs/z18.md). The 203 argument is superseded.
Exact Z(m,b) for three rows and four columns forbidden includes
Z(17,9)=96, Z(17,10)=105 and Z(m,11)=100,106,112 at m=15,16,17.
Z(17,12)≤121 is an upper bound only. This is a computational proof,
without formal proof assistant certification or a priority claim.

The stronger column extension check gives Z(16,12)≤114. The
independent [labelled census](verifiers/z18_union.cpp) confirmed
the seven-deletion exclusion with exact set agreement. Any improvement
on the benchmark must delete at least eight old ones and insert at
least nine new ones (Hamming distance at least 17). This uses the
earlier exclusions through six as well. See JOURNAL.md.

### Weight 200 excluded

**196 ≤ z(18,18;4,4) ≤ 199.** Two independent core enumerations,
restoration searches and profile checks. [Details](docs/z18.md#excluding-weight-200).
This is a computational bound. Neither endpoint is known here to be sharp.

Any matrix improving 196 has load at most 111 at every degree-eleven
vertex, by the [four-selection exclusion](docs/z18.md#stronger-degree-eleven-check).

**Z(17,12)=120**, forbidding three rows and four columns. The
[certificate](verifiers/z18_bound.py) and [two checks](docs/z18.md#exact-z1712120-and-a-second-proof-of-199)
give a second derivation of the square bound by parity.

For every improvement on 196, any ten neighbours have combined load
at most 104, by [two support enumerations](docs/z18.md#width-ten-replay).

In a hypothetical weight-199 square, any ten neighbours have combined
load at most 103. Both weighted packing checks exclude 104.

### Weight 199 excluded

**196 ≤ z(18,18;4,4) ≤ 198.** Two independent width-eleven packing
enumerations (`build/eleven` and `build/eleven2`) exclude load 111
across all maximum row degrees 7 through 11 (`verifiers/z18_198.py`),
completing the shorter finish in [docs/z18.md](docs/z18.md#shorter-conditional-finish-at-198).
Together with `verifiers/z18_199.py` (which establishes the prerequisite
bounds $Z(17,12)=120$ and degree-11 load $\le 111$ for $E \ge 197$),
this rules out weight 199 without symmetry or regularity assumptions.
Computational bound; no priority claim.

### Stronger local bounds for weights 197 and 198

- **Any improvement on 196 ($E \ge 197$)**:
  - Every eleven neighbours have combined load at most **110** (both
    `eleven_mt` and `pilot_eleven197` exclude load 111 with required
    outside excess $\ge 5$ across all maximum row degrees 7 through 11).
  - Every twelve neighbours have combined load at most **119** (and by
    column deletion, $P(d) \le \lfloor 119d/12 \rfloor$ for $d \ge 12$,
    so $P(13) \le 128$): any weight-120 core of 12 neighbours must have
    all 12 columns of size 10 (by $P(11) \le 110$), row sizes in
    $\{6,7,8\}$ with $q \in \{1,\dots,9\}$ eights, and both
    `solvers/z18_twelve_mt.cpp` and `verifiers/z18_twelve_mt.cpp`
    independently exclude **every** such $17\times12$ weight-120 core
    across all $q = 1..9$ (`NO_CORE`).
- **Any hypothetical weight-198 square ($E = 198$)**:
  - Every ten neighbours have combined load at most **103** (both
    `pilot_ten198` and `pilot_ten198_B` exclude load 104 with required
    outside excess $\ge 4$ across all maximum row degrees 7 through 10).
  - Consequently $d(d-1) - P(v) - (13d - 143) \ge 0$ for every vertex,
    with equality only at $d \in \{10, 11, 12\}$ and exact loads
    $P(10) = 103$, $P(11) = 110$, $P(12) = 119$.
  - From $P(v) = 10d_v + (n_{12}(v) - n_{10}(v))$, every 10-vertex has
    $n_{12}(v) - n_{10}(v) = 3$, every 11-vertex has
    $n_{12}(v) = n_{10}(v)$, and every 12-vertex has
    $n_{10}(v) - n_{12}(v) = 1$. Both sides have the exact same degree
    sequence $[10^k, 11^{18-2k}, 12^k]$ with
    $k \in \{0, 3, 4, 5, 6, 7\}$ (small class size excludes 1 and 2, and [parity excludes 8 and 9](docs/z18.md#parity-in-the-degree-classes-at-weight-198)).

### Load-119 degree-12 exclusion progress (Solver A; Verifier B pending)

To eliminate $k \in \{3..7\}$ at $E = 198$ (reducing $E = 198$ solely to 11-regular $k = 0$), a degree-12 vertex's $17\times12$ core has weight 119, column sizes in $\{9, 10, 11\}$ with $c_9 - c_{11} = 1$, row sizes in $[4, \text{firstRow}]$, and must pack $\le 6$ outside columns of sizes in $\{11, 12\}$ with total excess $\ge 7$. On Solver A (single-check; independent reverse-order Verifier B written in `verifiers/z18_119_first7_B.cpp` and `verifiers/z18_119_d4_B.cpp`, not yet completed):
- `first = 12, 11, 10` (`solvers/z18_119_d4.cpp`): EXCLUDED (`0` leaves, 0.32 s total). B independently confirmed all three maxima.
- `first = 9` (`solvers/z18_119_d4.cpp`): EXCLUDED (`1,473` valid cores, `0` packs of excess $\ge 7$, 1m12.7s).
- `first = 7` (all 17 rows of size 7): EXCLUDED across all 3 exhaustive subcases — `pair >= 6` (`solvers/z18_119_first7_pair6.cpp`, 0 leaves, 7.1 s), `pair <= 5, c11 >= 1` (`solvers/z18_119_first7_col11.cpp`, 306,838 $K_{3,3}$-free $11\times11$ submatrices, 429,384 cores, 0 packs, 16.8 s), and `pair <= 5, c11 == 0` (`solvers/z18_119_first7_col10.cpp`, 9,704,422 $K_{3,3}$-free $10\times11$ submatrices, 127,395 cores, 0 packs, 4m23.9s).
- **Remaining case for degree-12 at $E = 198$**: `first = 8` (`2,632` depth-4 tasks in `solvers/z18_119_d4.cpp`), plus Verifier B cross-check for `first = 7, 9..12` and `first = 8`.


### Edge anchors in the regular weight-198 case

Every hypothetical 11-regular solution has a heaviest edge
anchored 10 by 10 block with 56 through 60 ones. Two checks rule
out 61 and 62, and a counting argument rules out 63 or more.
The upper endpoint 60 is attained by a block in isolation.
See [the edge anchor](docs/z18.md#an-edge-anchor-in-the-11-regular-case).

The two independent strip enumerations and both completion
checks also agree at weight 58. A hypothetical 11-regular
198-one square must have a heaviest corner of weight 56 or 57.
The full 196–198 interval is still open.

At weight 57, both corner enumerations agree. Two completion
algorithms tested all 60,872 right strips, and a transposed
search tested 30,322 strips. None completed to an 11-regular
square. The primary search at weight 56 is also complete. It found
192,255 strips over all 146,688 corner representatives and no
regular or one-defect completion. The independent completion
verifier also rejected all 192,255 strips. This closes the
11-regular case of weight 198. The nonregular cases keep the
global upper bound at 198. See the
[range receipts](experiments/z18/edge56-ranges.tsv).

At a degree-12--degree-12 edge in a hypothetical nonregular
198-one square, the load-119 cores give an eleven-by-eleven
corner with line sizes three through seven. A triple-union
argument bounds each wing by 45 marks. Exact wing and core
enumerations exclude corner weights 63 and 64, and both
profile checks exclude weights 69 through 73. At weight 69,
the only two corners each leave space for at most 36 outside
marks, and a load-119 core needs 39 there. The remaining
possible weight at such an edge is 65. At weight 68,
both corner searches returned the same 92 ordered corners and
both core checks rejected every extension. At weight 67, two
core searches agreed on 20 extensions and both packing checks
excluded all of them.

At weight 66, the packed search produced 334,037 ordered
corners. Two completion checks agreed on all 18,454 load-119
cores. Both packing checks rejected every core.

### Balanced Zarankiewicz bound at 197

**196 ≤ z(18,18;4,4) ≤ 197.** The [two-page note](paper/z18-bound197.pdf)
summarizes the exclusion. The [proof and replay](docs/z18.md#excluding-weight-198)
exclude weight 198 in both degree regimes. In the last
nonregular case, 9,424 wing representatives at weight 65
produced 1,931 strips and 1,379 distinct corner row lists.
Both core searches agreed on 19 load-119 cores, and both
packing checks excluded every one. The 196-one lower
certificate passes both independent matrix verifiers. Lean also
checks the [196-one certificate and the tight-vertex counting step](lean/Z18.lean).

At weight 197, two [width-ten checks](docs/z18.md#a-width-ten-restriction-at-weight-197)
reduce the load cap for ten neighbours to 103. Four
[CPU construction runs](experiments/z18/construct197-cpu.jsonl)
found no witness. The best run tied the previous minimum of
12 forbidden rectangles.

Two complete enumerations and two independent completion
checks further lower the [ten-neighbour cap to 103](docs/z18.md#a-width-ten-restriction-at-weight-197).
This forces at least ten tight vertices attaining the load
caps at degrees 10, 11 or 12 in any 197-one square.

Two exact searches find no 197-one extension after replacing
any two through six rows or any two through six columns
of the 196-one benchmark. One checks capacities of column
quadruples, and the other intersects fixed rows directly.
The [receipts](experiments/z18/197-benchmark-replacements.tsv)
give the covered ranges and digests.


The first exact pattern model rejects 364 of the 499 remaining
degree-profile pairs whose maximum degree is 15. It returns 100
feasible relaxations and 35 time limits. These are profile-specific
exclusions and do not eliminate degree fifteen.

The completed near-regular search excludes the 197 profile with one
ten and seventeen elevens per side. [Coverage and replay](docs/z18.md#a-near-regular-edge-reduction-at-weight-197).

## Kernel verification progress · 1 January 2027

There is no kernel proof of z(18;4) ≤ 196 or ≤ 198. The native Lean proof of
196 above still relies on compiler trust. Proved in Lean 4.36.0 with the three
standard axioms:

- [`upper_of_loads`](lean/leaps/exact/Finish196.lean): 196 follows from two load
  caps, both open in the kernel.
- [`exclude`](lean/leaps/outside/Link.lean): a short certificate bounds the
  columns outside a given core. The kernel used it to exclude 100 sampled
  cores at weight 199 ([Bench.lean](lean/leaps/outside/Bench.lean)).

See [NEXT_STEPS.md](NEXT_STEPS.md) for the plan and the open gaps.
