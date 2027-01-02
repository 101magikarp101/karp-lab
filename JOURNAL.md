# Research journal

Dates in UTC. A comparison with a named source is always scoped to its version.

## 2026-12-27 · 05:57–06:02 · reconnaissance

Empty checkout. Resource ceiling 4 CPU equivalents, 32 GiB RAM. Tools include Python 3.12, SciPy, G++ and pdfLaTeX. Observed network grant after initial denials. Recorded source access and limitations in [the audit](research/SOURCES.md).

Initial hypothesis: recent symmetry and transform searches make undifferentiated Hamming covering, difference triangle and common AI benchmark runs poor bets. Look also for structure in short strings where shifts break coordinate symmetry, small finite planes and mixed alphabet *upper* bounds. Check newer proceedings and repositories before assigning scores. No numerical result claimed.

## 2026-12-27 · 06:02–06:15 · selection

Read primary papers and recent code/data disclosures. The 20-item [ranking](RESEARCH.md) records the pre-search baseline. Recent Hexagon and DataCite deposits were essential. An asymptotic improvement, an interval result, a modular result and a fixed-size packing each make different assertions. Reject apparent opportunities at binary non-overlap length 30, arbitrary-host counterexamples, interval SR(9)–SR(11) and H(10,12).

Plan to verify the cyclic range 1–154 using Yang's appendix as a benchmark, extend order by order and independently audit the bad modulus. In parallel investigate cost-pruned packing of 12-mark rulers with a slack variable for unused points. A symmetric reduction is promising for the twelve-colour interval problem but does not justify a negative conclusion.

## 2026-12-27 · 06:15–06:18 · independent models

Converted and checked 180 numerical controls. Found a mismatch between Tables II and IV in Xiu et al. for H(9,13), documented with the benchmarks. A negative test initially reused a distance in *different* classes. Both checkers correctly accepted it. Moved it to positive tests and added a within-class progression as a rejection. Exhaustive two-colour tests give first failure at cyclic order 5 and interval length 8.

## 2026-12-27 · 06:18–06:29 · cyclic structure

An exhaustive minimum-third search reproduces the order-181 obstruction in 8.32 CPU seconds. The difficult branch is e = 3. The [proof and replay](docs/obstruction.md) use only finite integer operations.

Built affine orbit libraries with `build/modular n r cap`, logging [counts and CPU time](experiments/modular-libraries.jsonl). First sweep n = 155–165 with r = 11 and cap 2000, n = 166–180 with r = 12 and no cap, then n = 155–178 with r = 11 and cap 16000. The 12-mark library changes drastically with order, from 6 at 166 to 1802 at 179. Four CPU equivalents available, used up to three concurrent single-thread queues with 1800 CPU seconds, 2 GB address space and 32 MiB per file per queue.

Hypothesis for odd k = 15. Let the union of the first three colours be invariant under a reflection, then choose six reflected pairs. Align two 12-sets A and B with overlapping s-subsets and use A and f(B) as the actual colours. The complement inside their reflection closure, plus the fixed point for odd n, has to be Sidon too. The first variant with s = 7 and no internal pairs produced 40 outputs at 178 but none at 179. Reducing s to 6 and allowing a fixed point or one internal pair yielded **10 candidate cores at 179**, see [log](experiments/cores.jsonl). These are outputs, possibly equivalent, and do not yet certify a partition. Next test exact cover on the remaining reflection pairs.

## 2026-12-27 · 06:29–06:34 · first verified extension

Project each eligible row to its occupied reflection pairs or translation cosets. Require distinct projections within the row. A cover of the quotient lifts by applying the group to each chosen row. The last row is a lookup by its exact support. Translation by n/5 worked for n divisible by five, with an enlarged 11-mark library needed at 170 and 175. Translation by n/3 solved 171, 174 and 177. The 177 translation run took 2.4 CPU seconds compared with 112 for a reflection solution. The internal-pair variant at 179 worked in 46 CPU seconds. Both independent validators accepted all saved words. See experiments/cyclic15.jsonl for the actual seeds, supports of the initial three colours and work counts. No global priority assertion.

## 2026-12-27 · 06:35 · modular threshold closed

Order 176 completed on attempt 59 after 75.87 CPU seconds. It was included in bf42dcb while the range check still used the conservative endpoint 175. Re-ran both implementations requiring all 180 moduli, then replayed the known obstruction twice. Both complete runs returned empty at 181 for 13 marks. Hence M(15) = 181. The [two-page note](paper/cyclic15.pdf) is an unsubmitted draft.

## 2026-12-27 · 06:44–06:47 UTC · independent check at 181

Pulled `ce4156d` and reproduced all eight tests and `make verify15`. The
two original checkers accepted the full range. A separate enumeration by
circular distance exhausted three cases at 181 in 18.54 CPU seconds.
The [argument and counts](docs/obstruction.md#independent-check-by-circular-distances)
give a second check of the upper bound. The run was deterministic, with a
limit of 1,800 CPU seconds and 5,000,000 KiB of address space.

## 2026-12-27 · 06:44–06:53 UTC · sixteen colours through 199

Checked the 13- and 14-mark spectra in Gordon, version 3, §III. Both
validators accepted [the new words](records/cyclic16.tsv). The first
uncovered order is now 200.

For multiples of four through 192, translation by a quarter of the order
sufficed. At 196 none of the three 13-mark bases projected to 13 distinct
sites modulo 49. A reflection worked there. At odd orders we placed 0
in just one class of the first reflected pair. Sampling three initial
pairs usually left five rows to find. At 199 we sampled four pairs and
used 85,000 bases for the remaining 12-mark rows.

The sampling and quotient searches used seed 1601. We kept the exact
initial words in the [log](experiments/cyclic16.jsonl). At 198 the first
two cores failed with 12,000 bases each. The third worked in 5.50 CPU
seconds. A separate trial with 36,000 bases also succeeded. Searches
used at most four concurrent workers, each with a budget of 1,800 CPU
seconds and 5,000,000 KiB of address space. The libraries are disposable.

## 2026-12-27 · 06:50–06:55 UTC · Lean check

Lean 4.24.0 accepted the positive range through 180 with fifteen colours
and through 199 with sixteen. The [Lean notes](lean/README.md) describe
the use of native evaluation and the explicit size hypothesis in the
first-failure theorem. Replacing the first sixteen-colour word with a
three-character string in a temporary copy caused the proof to fail.

## 2026-12-27 · 06:52–06:59 UTC · translation searches

At 208 the translations of orders 16 and 8 failed on the first 390 bases.
I stopped the original four-translate search after about 65 seconds to
use affine symmetry. Fixing the first row and removing duplicate supports
found a cover at the 82nd eligible base in 0.15 CPU seconds after library
generation. At 200, a run with 3,500 short bases failed and a run with
12,000 succeeded. Both used seed 1601 and a limit of 40 million nodes.
The [saved searches](experiments/cyclic16.jsonl) reproduced both words
from regenerated libraries. Both independent validators accepted them.

## 2026-12-27 · 06:54–07:02 UTC · direct enumeration on the remaining pairs

At 201, five trials using four preliminary pairs and a library of 480,000
short rows did not find a cover. With five pairs from the full 48-base
13-mark library, the first saved core left 36 pairs. Direct enumeration
gave 10,401 eligible rows and a cover. At 202 the first 12 cores from a
ten-base sample failed. The second core from the full 35-base library
worked with 7,839 eligible rows. Both constructions used seed 1601.

Both words passed the sum, displacement and Lean checks. Running
`python3 experiments/replay.py 201 202` rebuilds both completions from
their cores in about 22 CPU seconds. Each replay had a limit of 600 CPU
seconds and 5,000,000 KiB of address space.

## 2026-12-27 · 06:57–07:04 UTC · groups of order four

At 204, looking up the last 12-mark row in libraries of up to 15,000
bases failed. Lifting the twelve complementary cosets directly worked
on the 389th tested complement. At 205 a multiplier of order four gave
51 free orbits and the fixed point 0. At 206 a reflection and a half
turn gave 51 free orbits and one pair. The [construction notes](docs/cyclic16.md)
explain how deleting repeated sites resolves these short orbits.

The deterministic searches used 135, 178 and 185 bases respectively.
Generating the libraries took 139, 126 and 130 CPU seconds, each within
a 240-second limit. The solver then reproduced all three words from the
libraries in under eight CPU seconds in total. Both validators and Lean
accepted the three results. The same four-image approach with multiplier
91 at order 202 produced no cover from 35 bases.

## 2026-12-27 · 06:57–07:05 UTC · order 203 closes the gap through 206

From 85 affine bases we generated 799,680 projected 13-mark rows.
Each trial fixed the central row, sampled two more disjoint projected
rows and searched the remaining list for three mutually disjoint rows.
The [completion](docs/cyclic16.md#enumerating-the-last-reflection-pairs)
then used only the 24 remaining reflection pairs.

Seed 1605 succeeded on the 153rd core, with 38 eligible rows and a pair
of complementary supports. I stopped the other queues after 2,091 and
1,825 cores for seeds 1603 and 1604. The limits were 1,500, 1,100 and
1,200 CPU seconds respectively for seeds 1603, 1604 and 1605, with
5,000,000 KiB of address space per worker.

Both independent checks and Lean accepted the result. Given the published
size bound at 209, Lean also checked the reduction to exactly two
possibilities for the first failure, 207 and 209.

## 2026-12-27 · 07:05–07:10 UTC · bounded searches at 207

The uncapped 13-mark library produced 493 bases in 161.71 CPU seconds.
The [reflection search](docs/cyclic16.md#the-remaining-order-207)
gave 3,774,408 eligible images before removing duplicate projections.
None of these three batches found a partition.

| Seed | Sampled prefixes | Branches | Last-row lookups | CPU seconds |
|---:|---:|---:|---:|---:|
| 1607 | 3,500 | 223,298,535 | 385,731 | 66.30 |
| 1608 | 7,500 | 478,068,249 | 826,534 | 159.79 |
| 1609 | 7,500 | 478,604,773 | 826,608 | 158.66 |

The prototype used CPU limits of 240, 210 and 210 seconds, respectively,
and 5,000,000 KiB of address space per worker. The saved solver uses
portable packing and dynamically sized buffers. I repeated the first
100 trials of each seed with it. All three branch and lookup counts
matched. These are sampled trials with possible repeats.

For the multiplier of order 11, a scan of all affine images found no
13-mark row meeting at most five long orbits. The independent translation
check found a minimum of six in 102,051 translated bases. This closes
that particular route within the library. Order 207 remains unresolved.

## 2026-12-27 · 07:14–07:25 UTC · faster search at 207

The four initial queues completed 44,300 recorded trials. I stopped seeds
1701 and 1702 at their last recorded checkpoints to benchmark batching.
Seeds 1703 and 1704 each ran to 15,000 trials. Limits were 900 CPU seconds,
2,800,000 KiB of address space and 8 MiB per file. The
[run summaries](experiments/reflect207.jsonl) omit partial checkpoints.

A sample of 20,480 remainders had a mean of 5,772 eligible rows and
a standard deviation of 161. Instead of sorting by this small variation,
the [batched search](docs/cyclic16.md#reusing-the-first-two-pairs)
reuses two pairs of classes and checks whether compatible rows cover the
remaining sites. The prototype processed about 500 trials per CPU second
on the four-CPU server, up from about 45. These rates include different
amounts of reuse. A trial with a shared prefix can be correlated with
other trials in the same batch.

For seed 1811 the first 1,100 trials with batch size 512 gave 67,945,855
branches and 285,819 full unions in both the prototype and the saved
solver. The exact-cover tests passed with and without vector instructions.

## 2026-12-27 · 07:16–07:33 UTC · order 207 checkpoint

The batched prototypes recorded **1,225,000 trials** across seeds
1802–1805 without a partition. The [log](experiments/reflect207.jsonl)
keeps one row per seed. CPU times exclude the initial library load.
Seeds 1802 and 1803 finished their limits of 450,000 and 65,000 trials.
I stopped 1804 and 1805 before their limits of 450,000 and 520,000
and counted only their last complete checkpoints. Seed 1806 ran with
a limit of 500,000 trials and stopped before its first summary. Its
work is excluded. No search workers remain active.

The unrestricted affine enumerator also reproduced the published
14-mark exclusions at [207 and 209](docs/obstruction.md#fourteen-marks-at-207-and-209).
The independent distance verifier passed the small composite controls.
Lean checked the [pair pruning lemma](lean/README.md#work-in-progress-on-upper-bounds).
The full distance runs and the Lean size bounds remain open tasks.

## 2026-12-27 · 07:41–07:47 UTC · independent 14-mark exclusions at 207 and 209

Pulled `7d4ed5d` on a 4-CPU Xeon server (15 GiB RAM, AVX2/BMI2, no AVX-512)
and reproduced `make test verify16` and `make lean lean-search` with Lean
4.24.0. Rebuilt `build/207.txt` with `build/modular 207 13 0` in 295.96 CPU
seconds; the SHA-256 digest matched `82b30f76...f6eddb` (493 orbits).

Completed both pending circular-distance exclusions under `ulimit -t 1800 -v 3000000 -f 8192`:

- `build/distances 209 14 --units` exhausted cases `3`, `4` and `0` in
  286.21 CPU seconds and returned `empty` ([log](experiments/distances209.jsonl)).
- `build/distances 207 14 --units` exhausted cases `3`, `4` and `0` in
  310.03 CPU seconds and returned `empty` ([log](experiments/distances207.jsonl)).

Together with [the affine enumerator runs](experiments/obstructions16.jsonl),
these give two independent exhaustive proofs that no 14-mark Sidon set exists
modulo 209 (so $M(16) \le 209$ without relying on Gordon's published table)
or modulo 207 (forcing class sizes $15 \times 13 + 12$).

## 2026-12-27 · 10:06–10:11 UTC · full affine symmetry at 207

Resumed from `374ab95` on two CPU equivalents and 8 GiB. Reproduced
`make test verify16` and regenerated the 493-row library. An
[orbit enumeration](docs/cyclic16.md#a-necessary-asymmetry-at-207)
using sums excluded invariant full rows under all involutions in 6.7
CPU seconds (limit 120 seconds, 500,000 KiB). The other prime orders
are obstructed by the unique short row. These checks concern an entire
partition. Next examine partial orbits of full rows under order 11.
The library hash matched after 233.19 CPU seconds (limit 900 seconds,
3,000,000 KiB). `experiments/affine207.py` independently found maximum
intersection 9, 12 and 2 for multipliers 91, 116 and 206 respectively.

## 2026-12-27 · 10:11–10:13 UTC · partial order-11 developments

Four normalized anchors allow six or more disjoint images. For all
88 patterns retaining 8–11 images, even packing the remaining full
rows fails. Two [searches](docs/cyclic16.md#partial-orbits-of-eleven-full-rows)
agree on every candidate count and maximum extension. CPU times 2.61
and 14.20 seconds, cap 180 seconds each, 2,000,000 and 1,500,000 KiB.
Both were deterministic. Seven images would leave roughly 5,000
candidates per case with eight more rows to pack. This is a restricted
route and a much larger clique computation.

## 2026-12-27 · 10:13–10:16 UTC · AVX-512 on EPYC 9V74

Replayed seed 1811 for 1,100 trials in batches of 512 with the full
library (60 CPU seconds, 1,000,000 KiB per benchmark). A discarded
prototype using a disjointness graph and bitset intersections took
24.93 CPU seconds. The old AVX-512 union solver took 19.51. Compressing
in registers followed by full-width stores took 3.27 seconds. All
three had 67,945,855 branches, no solution. Both union solvers had
285,819 full unions. The stores use the existing eight-word padding.
I stopped the original seed 2000 run after 283 CPU seconds before
its first summary to restart with the faster version. No partial
trials were counted. The seed 1811 benchmark repeats old trials.

## 2026-12-27 · 10:16–10:19 UTC · alternative reflection centres

The [central-pair classification](docs/cyclic16.md#putting-zero-in-the-short-class)
adds 74 choices with zero in the 12-set. The C++ midpoint routine and
the independent Python scan over all shifts agree. Seed 2100 tested
100 prefixes (batch 512, 60 CPU seconds, 1,000,000 KiB) with 6,537,152
branches and 26,295 full unions, no cover. This control is outside the
logged trial count. `make test verify16` passed including the new test.

A separate discarded first-row filter using incidence masks and indexed
gathers took 4.71 CPU seconds on seed 1811 (1,100 trials, batch 512,
same caps), with the same branch and union counts. The result does
not justify replacing the simpler register-compression kernel.

## 2026-12-27 · 10:16–10:19 UTC · seeds 2000 and 2001

Completed both 50,000-trial ordinary batches (512 per prefix, limit
1,200 CPU seconds and 3,000,000 KiB each). No cover. The [log](experiments/reflect207.jsonl)
now counts 1,325,000 batched trials, with overlap possible. The
replacement run of seed 2000 includes the interrupted prefix.

## 2026-12-27 · 10:19–10:22 UTC · pair unions under involutions

Both seed 2002 (ordinary) and 2101 (short centre) completed 50,000
trials with batch size 512 and no solution, limits 1,200 CPU seconds
and 3,000,000 KiB each. Total batched trials 1,425,000.

Preliminary [pair classification](solvers/paired207.cpp), deterministic
limit 180 CPU seconds, 2,000,000 KiB. For two disjoint full rows to
have invariant union their symmetric differences with their own images
must coincide. Normalize one row by a scale and translation by a fixed
point. Of 91, 116 and 206, only 116 admitted exceptional full pairs
not exchanged by the involution. Fourteen normalized pairs each cover
eight fixed points. To cover all 23, need two such pairs and seven
more fixed points in the pair with the short class. (In a coset of
size 23 a Sidon set has at most five marks.) Of 706 two-pair prefixes
the forced part of the 12-set was Sidon 3,560 times and the solver
found 624 completions to six classes, repeats possible. Tail search
and independent verification pending.

## 2026-12-27 · 10:22–10:25 UTC · pair-union reduction complete

The [two checks](docs/cyclic16.md#which-involutions-can-preserve-eight-pair-unions)
rule out 91 and 116 for eight invariant pair unions. At 116 the first
search checked 300 distinct tails in about 21 CPU seconds (cap 180,
2,000,000 KiB). The independent sum-based verifier normalized at the
full partner of the short row and checked 78 tails in 7.3 CPU seconds
(cap 120, 1,500,000 KiB). Both deterministic. The full-pair counts
matched for all three involutions. This justifies returning to the
ordinary and short-centre families for searches with paired unions.

## 2026-12-27 · 10:25–10:28 UTC · preliminary order-three enumeration

Seeds 2003 and 2102 completed 50,000 batched trials each, no cover,
same limits as 2002 and 2101. Running total 1,525,000 trials.

At order three a fixed-point-free translation partitions the group
into 69 triples. If four disjoint unions of three full classes are
translation-invariant, 17 triples remain for three full classes and
the short one. The [first enumeration](solvers/triples207.cpp) found
192 disjoint placements modulo normalization there but no valid short
complement. For a multiplier fixing 69 sites all the moving orbits
are also translation triples. Every invariant union of three full
classes found (834 ordered normalized triples) consisted of three
translates by 69. The symmetric difference between two projections
onto moving triples can have size at most three because each row may
double up in only one triple. Deterministic run, 9.71 CPU seconds,
120-second limit and 1,500,000 KiB. Independent check pending.

## 2026-12-27 · 10:29–10:30 UTC · independent order-three check

The [second enumeration](verifiers/triples207.cpp) reconstructed
the multiplier's third row by adjoining fixed sites using distances.
Both obtained 834 triples, all translates. For the translation
complement, the second program found 144 unordered disjoint placements
rather than 192. The original counted both orderings when the two
lifts came from the same projected image. Requiring the second lift
index to be smaller in that case gave agreement on 144 and no Sidon
complement. Runs took 10.68 and 9.42 CPU seconds under limits 120 and
180 seconds with 1,500,000 KiB each. [Proof](docs/cyclic16.md#four-disjoint-triples-of-full-classes).

## 2026-12-27 · 10:31 UTC · two reflection centres

The [translation argument](docs/cyclic16.md#allowing-two-reflection-centres)
makes a separate search with two centres redundant. It also works
for a separation of 69, the originally proposed special case. As
a second check, on each coset of the subgroup generated by twice the
separation, the shift by the separation acts as a permutation since
its double has odd order and the ambient order is odd. Thus the
translated region is exactly the original one. Seed 2004 completed
50,000 trials without a cover (1,200 CPU seconds, 3,000,000 KiB caps).

## 2026-12-27 · 10:32–10:34 UTC · short-centre checkpoint

Seed 2103 completed 50,000 trials (batch 512, limit 1,200 CPU seconds,
3,000,000 KiB), no solution. Total 1,625,000 batched trials. Unrolling
the AVX-512 union loop by 2, 4 or 3 on the usual 1,100-trial 1811
control cost 3.87, 3.84 and 4.15 CPU seconds against 4.31 in the same
session and 3.27 in an earlier baseline (60 CPU seconds, 1,000,000
KiB each). Same branch and union counts. Kept the simpler loop.

## 2026-12-27 · 10:32–10:35 UTC · packing seven-image remainders

On anchor (13,12) omitting images 0 through 3, two prototypes found
a maximum of seven further rows out of 5,009 candidates. A list-based
clique search used 18.3 CPU seconds and a [compressed version](solvers/clique8.hpp)
5.75 (limits 45 seconds, 1,500,000 KiB). It packs the subgraph of
each first vertex's later neighbors into consecutive bits, then
intersects adjacency sets. A first test with a large dense multipartite
graph was stopped after a few seconds. Replaced it by sparse controls
with known optima spanning the compression widths. Scalar and native
builds passed 512 controls each, including 500 brute comparisons.
`make test verify16` passed and the old 88-case table reproduced
exactly. No change yet to the certified seven-image upper bound.

## 2026-12-27 · 10:36 UTC · seed 2005

Seed 2005 finished in 154.23 CPU seconds without a cover, cap 1,200
seconds and 3,000,000 KiB. Total 1,675,000 completed batched trials.
The seven-image search is under way on anchor (13,12).

## 2026-12-27 · 10:37–10:38 UTC · independent eight-row decision

Built a [second test](verifiers/seven207.cpp) using translated
availability masks, filtering on the first two rows, and an exact
six-clique check on the surviving list. On anchor (13,12) omission
mask 15 it reproduced 5,009 rows and no eight-clique in 3.82 CPU
seconds, cap 60 seconds and 1,500,000 KiB. Scalar and native packing
controls and `make test verify16` passed. The [driver](experiments/checkseven.py)
independently generates the 120 cases. It checks the bound alone,
not the exact maximum when fewer than eight rows fit.

## 2026-12-27 · 10:36–10:39 UTC · first seven-image anchor

Anchor (13,12) finished in 182.84 CPU seconds, cap 1,200 CPU seconds
and 1,500,000 KiB. Its 22 previous rows matched. All 30 new cases
in [the first table](experiments/seven-13.tsv) gave maximum seven.
The independent eight-row decision is running on this anchor.

## 2026-12-27 · 10:40 UTC · independent anchor (13,12)

The independent program agreed on all 30 candidate counts (150,190
in total), returning no eight-clique each time. CPU time 119.8
seconds with a per-case cap of 60 CPU seconds, 1,500,000 KiB.
Added automatic comparison where the primary tables already exist.

## 2026-12-27 · 10:42 UTC · second seven-image anchor

Anchor (132,3) finished in 189.76 CPU seconds under the same limits
as (13,12). The old 22 results matched. Each of the [30 four-omission
patterns](experiments/seven-132.tsv) again allowed seven further rows.
Independent check in progress. Next use both translations of base 113.

## 2026-12-27 · 10:43 UTC · independent anchor (132,3)

Second check passed all 30 cases with 157,172 candidate rows in
total and no eight-row extension. CPU time 134.62 seconds in total,
per-case cap 60 seconds and 1,500,000 KiB.

## 2026-12-27 · 10:42–10:44 UTC · rank by remaining rows

The [optional ranking](docs/cyclic16.md#ranking-third-rows) on seed
2200, 1,024 trials and batch size 512, scored 16,384 proposals. It
tested 6,260,168 eligible tail rows, with 1,123,582 meeting the
least frequent site. The union test passed 410,341 times vs 277,005
without ranking. CPU times 3.84 vs 3.38 seconds, cap 90 seconds and
1,500,000 KiB. The saved version independently checked scores,
reproduced the counts in 3.58 seconds, and matched the ordinary 1811
control. `make test verify16` passed.

In a discarded diagnostic (cap 120 seconds and 1,500,000 KiB), count
ordered four-row disjoint branches using the least remaining site,
then count final nonpivot rows whose masks differ from the complement
by at most six bits, or by at most eight bits. Ranked counts were
136,842 branches, 299 and 9,673 near completions. Ordinary counts
were 113,036, 258 and 7,615. Neither control found an exact cover.
These small samples do not establish a gain in success probability.
Seed 2200 is excluded from the running total.

## 2026-12-27 · 10:46 UTC · third anchor and library restoration

Both checks completed (113,1). All 30 patterns gave seven additional
rows in the first search and no eight-clique in the second. Candidate
counts agreed exactly (159,643 total). Independent CPU time 144.37
seconds, limits as before. The primary 113 run continues on (113,10).

Stored the 493 bases in 20 KB of plain text. `make library207`
checks their sums and digest, and avoids spending 233 CPU seconds
regenerating on each fresh machine. Restored to a new path and
checked with `cmp` against this run's complete enumeration.

## 2026-12-27 · 10:47 UTC · all-witness distance mode

Added `build/distances n k --list` to continue after each solution,
printing every witness from the three circular-distance cases and
separate JSON statistics. The resulting affine orbits matched direct
definition-level checks on six small controls including composites.
`make test verify16 library207` passed. Feeding the original 493 bases
to the comparison script validated distinct canonical representatives.
That self-test alone does not establish completeness. Next use
`make crosschecklibrary207` to compare an independent full enumeration.

## 2026-12-27 · 14:33–14:39 UTC · library and proof checks

Pulled `53c7633` on a four-CPU EPYC with 16 GiB. All 18 tests and
both certificate checks passed. The [distance enumeration](experiments/distance-rows207.jsonl)
at 207 finished in 218.32 CPU seconds with a limit of 1,200 seconds,
1,500,000 KiB of address space and 8 MiB per file. All 2,900 witnesses
passed the sum test. The resulting 493 affine orbits matched the
saved library exactly.

Lean checked the [search completeness theorem](lean/SearchSound.lean)
and the small controls. The theorem concerns targets that satisfy the
distance and triple conditions. It does not yet supply a size bound.

## 2026-12-27 · 14:34–14:40 UTC · seven-image exclusion complete

Repeated both shifts for base 113 in 317.56 CPU seconds. All 44 earlier
cases and the 30 saved cases for shift 1 matched. For shift 10 the
[30 new cases](experiments/seven-113.tsv) each allowed seven additional
rows. The independent search agreed on all candidate counts (157,961
total) and ruled out eight additional rows in 105.47 CPU seconds.
The primary cap was 1,200 seconds and the independent cap was 60
seconds per case, each with 1,500,000 KiB of address space and 8 MiB
per file. Thus at most [six images](docs/cyclic16.md#partial-orbits-of-eleven-full-rows)
can occur in a partition.

## 2026-12-27 · 14:35–14:50 UTC · full Lean proof at 181

Lean 4.24.0 checked [the complete theorem](lean/Bound181.lean)
`Cyclic.firstFailure15` without a size hypothesis. A clean build
with `make LB=build/fresh-lean lean181` took 142 seconds on this host
with a 3,600-second CPU limit per process. The build compiles the
search definitions generated by Lean. The finite cases use
`native_decide`. The [case reduction](lean/Cases.lean) itself uses
only the standard logical axioms. Rebuilt and inspected the
[two-page draft](paper/cyclic15.pdf).

## 2026-12-27 · 14:34–14:53 UTC · reflection checkpoint

The [batched search](experiments/reflect207.jsonl) completed 1,200,000
new trials across three modes with no partition. Each seed ran for
150,000 trials, sharing two pairs per 512 trials. The limits per
seed were 1,500 CPU seconds, 2,750,000 KiB of address space and
8 MiB per file. The summaries group adjacent completed seeds by
mode. The cumulative count includes repeated prefixes and omits
performance controls.

## 2026-12-27 · 14:52–14:57 UTC · sharing a row scan

The [AVX-512 filter](solvers/cover65.hpp) now checks five first rows
per scan. Replaying seed 1811 for 4,096 trials per mode, batch 512,
gave identical decisions, branch counts and union counts before and
after the change. CPU seconds fell from 9.01 to 6.60 in ordinary
mode, 8.91 to 6.58 with short centres and 9.93 to 7.73 with ranking.
These timing controls had caps of 100 seconds and 1,800,000 KiB
per process and are excluded from search totals. All 427 controls
passed in native, scalar, AVX2 and sanitizer builds.

## 2026-12-27 · 14:42–15:01 UTC · the two possible first failures in Lean

[Lean at 209](lean/Bound209.lean) ruled out 14 marks and proved
`Cyclic.firstFailure16_cases` with no size hypothesis. The normalized
triple of type 3 took 829.37 CPU seconds. The remaining cases and
assembly took 295.59. The limits were 10,800 and 7,200 CPU seconds,
respectively. The proof uses the same compiler trust as at 181.
The [class-size argument](lean/Profile.lean) also passed its axiom
check. The existence question at 207 remains open.

## 2026-12-27 · 15:06–15:08 UTC · reconciliation at 207

Resumed from `34bf0d8` on the two-CPU EPYC (8 GiB) after a workspace
interruption during the previous push. The earlier local seven-image
table for base 113 is byte-identical to the one on GitHub. Compared
the recovered independent checks against all four current tables by
base, shift and omitted mask. All 120 matched, with 624,966 candidate
rows in total and no eight-row extension. The recovered distance run
(269.41 CPU seconds, 1,200-second cap and 1,500,000 KiB) had the
same node counts at all depths as the logged run. Its 2,900 witnesses
again gave exactly 493 canonical affine orbits. All 19 tests, the
native and scalar controls and `make verify16 library207` passed.

## 2026-12-27 · 15:10 UTC · ordinary seed 4000

50,000 trials, 512 per batch, no partition. CPU time 139.42 seconds
under a 1,200-second cap with 3,000,000 KiB and 8 MiB per file.
Total 2,925,000 trials with possible overlap.

## 2026-12-27 · 15:12 UTC · ranking and second pivots

The previous solver completed seed 4100 in ranked mode, 50,000 trials,
512 per batch, 149.60 CPU seconds, 1,200-second cap and 3,000,000 KiB.
No cover. Total logged batched trials 2,975,000.

The new [second pivot](docs/cyclic16.md#reusing-the-first-two-pairs)
uses a frequency threshold. On seed 1811 with 4,096 trials and batch
512 it cut branches from 260,393,241 to 190,566,339. The number of
union hits rose from 1,084,308 to 1,247,388. With a shared scan across
several groups of second choices the prototype took 10.39 and 10.16
CPU seconds vs 12.05 for the previous solver. The same scan without
the pivot change preserved both counts. Initial comparisons used
1,100 and 2,048 trials with the same seed and batch size. Timing
caps 90–150 seconds, 1,500,000–1,800,000 KiB. All benchmarks are
excluded from trial totals. No cover in any control.

Final checks on seed 1811, 4,096 trials with and without the option,
gave the same respective counts, 11.27 and 10.97 CPU seconds (cap
180 seconds, 2,000,000 KiB). The pivot is optional since timing
differences vary. All 971 exact-cover and 1,197 frequency controls
passed natively, in scalar mode, with AVX2 and under UBSan. All 19
regressions and both colour validators passed.

Seeds 4001 (ordinary) and 4200 (short centre) used the frequency
pivot on 50,000 trials each at batch 512. No cover. CPU times 129.859
and 131.486 seconds, each capped at 1,200 CPU seconds, 3,000,000 KiB
and 8,192 output blocks. Logs in experiments/reflect207.jsonl.

### Puncturing order 207

Sample three full pairs of opposite colours, then enumerate disjoint
quadruples among all compatible reflected supports. Test the remaining
twelve sites by branching on signs and pruning repeated circular
distances. Seed 1, batch 512, limit 5,000 trials (140 CPU seconds,
2,000,000 KiB) reached a lift on trial 190 after testing 21,454
quadruples in 4.34 CPU seconds. Inserting zero into a short class
failed. Saved G as a singleton and verified the other sixteen classes
on the remaining 206 sites using both independent validators.

The tracked generator reproduced the exact punctured word at seed 1
and limit 190 in 3.23 CPU seconds. All 20 regression tests and both
range validators passed after sharing projection code. Dense seed 4101
with the frequency pivot completed 50,000 trials (512 per batch) in
156.029 CPU seconds without a cover. Same caps as seed 4001.

### Local obstruction for the punctured word

All 3,003 choices of eight preserved full classes leave room for at
most six more full rows. The disjointness graph program took 35.53
CPU seconds (cap 120), and the independent direct recursion took 35.11
(cap 300). Both were limited to 2,000,000 KiB and agreed case by case
on 3,078,024 candidates in total. Reproduce with make crosscheckrepair207.

Seeds 4002 and 4201 completed another 100,000 reflection trials
with the frequency pivot, split evenly between ordinary and short
centre, no cover. CPU seconds 108.456 and 118.255. Same caps as 4001.

An incidence bitset prototype on seed 1811 at batch 512 took
6.32 CPU seconds for 2,048 trials with scalar bit extraction.
Compressing 16-bit row indices before gathering took 5.03 vs
5.55 for the existing solver. Padding all incidence sets to a whole
vector gave 9.94 vs 10.73 CPU seconds for 4,096 trials. Counts
agreed exactly (190,566,339 branches, 1,247,388 union hits at 4,096).
Prototype caps 90 seconds and 2,000,000 KiB. Controls excluded.

The integrated incidence path used 9.53 CPU seconds on the 4,096
trial control (160 CPU second cap, 2,000,000 KiB). Branch and union
counts matched. The new length controls cover 511 to 65,537 rows
at selected boundaries. Native, scalar, AVX2 and UBSan passed 1,019
exact-cover and 1,197 pivot controls. make test verify16 passed.

### Two involutions on separate regions

Seeds 4102 (dense, before packed filter) and 4003 (ordinary, after)
finished 50,000 trials each in 134.862 and 110.637 CPU seconds with
the frequency pivot and the same caps as 4001. No partition.

Preliminary mixed-pair calculation. If a region comprises one or two
full pairs, its size is coprime to 207. A second symmetry of its
complement also preserves this region. The commutator is a translation
and therefore trivial. Centre the two commuting involutions at zero.
With distinct multipliers their group has four elements. Match two
pair unions by their symmetric differences with an image under a
second multiplier. The C++ prototype found no single pair and 2,384
combined supports of two pairs up to scaling. Only three were specific
to one pairing type. None allowed the fixed sites outside to be
covered by the required exceptional pairs and short pair. Prototype
caps 90–120 CPU seconds, 2,000,000 KiB. The integrated solver used
17.21 CPU seconds (cap 150 seconds, 2,000,000 KiB), table digest
bfd7ae91050669ff14b766fabbc7896a4ebe5a0d89a15c899875a6f273e4566f.
Await independent verification before promoting.

## 2026-12-27 · 15:33 UTC · AVX2 Cover65 and bit-sliced frequency pivot

Replaced the scalar fallback in `Cover65::rare_pivot` with a portable
11-plane bit-sliced carry-save adder (CSA) column counter and bit-sliced
threshold comparator, and updated the AVX2 path in
[solvers/cover65.hpp](solvers/cover65.hpp) to use a chunk-major incidence
layout, branchless pivot splitting, and 20-lane shared union scans.

On the 4-CPU AVX2 Xeon host (seed 1811, 4,096 trials, batch 512,
excluded from search totals), CPU time fell from 22.04 to 17.96 seconds
in ordinary mode and from 32.39 to 18.62 seconds with `--rare`, with
identical counts (260,393,241 / 1,084,308 and 190,566,339 / 1,247,388).
Native, scalar, and UBSan+ASan builds all passed 1,019 exact-cover and
1,197 pivot controls, and `make test verify16` passed.


## 2026-12-27 · 15:34 UTC · mixed regions verified

The orbit-based verifier matches all 2,384 scale classes. It checked
78,573, 78,573 and 78,672 unscaled supports for the three multipliers.
Only two normalized 13-sets fit inside a 25-site invariant region.
Both complements gave 75 unordered sums in a separate Python check
(cap 20 seconds, 500,000 KiB). The two C++ checks rejected both by
differences and sums. make crosscheckmixed207 took 35.46 CPU seconds
including compilation, per-process caps 180 CPU seconds, 2,000,000 KiB.
The paired207 and checkpaired207 controls reproduced the earlier 300
and 78 tails. All 20 regressions and both range checks passed before
integrating the concurrent AVX2 checkpoint.

Seeds 4202 and 4004 ran 50,000 trials each with packed row indices,
no cover. CPU seconds 101.035 and 98.7194, same caps as 4001.

## 2026-12-27 · 15:38 UTC · the short pair in a 51-site region

The affine maps can always be centred together by averaging modulo
the translation subgroup preserving the region, then shifting each
region's classes within its own support. See docs/cyclic16.md.
Two computations found the same 17 scale classes of 51-site regions.
Only one complement needed a six-pair cover search. Both searches
ruled it out. The prototype used 5.63 CPU seconds for classification
and 28.30 for the tail, with 120 and 150 second caps. Final primary
calculation 39.52 seconds (cap 150), verifier 80.12 (cap 300), each
2,000,000 KiB. Verifier checked the prototype table, then cmp
confirmed the primary table identical. make test verify16 passed
and make crosscheckmixed207 gave the same 52-site table and digest.
Seed 4103 ran 50,000 dense trials without a cover, 124.414 CPU
seconds with the same caps as 4001.

## 2026-12-27 · 15:39 UTC · 4-CPU AVX2 reflection wave 1 (200,000 trials)

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5000 (ordinary): 207.171 CPU seconds.
- Seed 5001 (ordinary, `--rare`): 215.656 CPU seconds.
- Seed 5100 (`--dense --rare`): 252.576 CPU seconds.
- Seed 5200 (`--short-centre`): 204.533 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 3,675,000 (with possible overlap).


## 2026-12-27 · 15:42 UTC · three-pair search design

For three full pairs, normalize a pair with the largest number of
partially occupied Klein four-group orbits. One other pair must cover
a majority of any odd list of its missing halves. After choosing it,
look up the third pair by the remaining partial orbits. For the first
131,072 second candidates at multiplier 206 two implementations of
the column-count filter gave 10,530,359 candidates and 565,566
lookups in 4.44 and 3.02 CPU seconds (120 and 75 second caps).
No support in this partial control. The tracked program passed
589,824 majority checks and matched direct enumeration on 260 toy
rows (65 second cap). Each cap includes a 2,000,000 KiB memory limit.

Seeds 4005 and 4203 completed 50,000 trials each in 116.226 and
111.207 CPU seconds, no cover. Same caps as 4001.

## 2026-12-27 · 15:44 UTC · preliminary 78-site supports

The first program completed 116, 91 and 206 in 6.75, 20.43 and
47.05 CPU seconds. It gave 0, 10 and 50 supports up to scales.
The saved three-116.txt is intentionally empty. Each program was
capped at 300 CPU seconds and 2,000,000 KiB. A direct CRT check took
8.53 CPU seconds for 116 (cap 100, same memory) and also found no
such support. Other independent checks pending. Seed 4104 finished
50,000 dense trials in 118.319 CPU seconds, no cover, same caps as 4001.

## 2026-12-27 · 15:46 UTC · 4-CPU AVX2 reflection wave 2 (200,000 trials)

Completed four more concurrent 50,000-trial runs at batch size 512 on
the 4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5002 (ordinary): 206.912 CPU seconds.
- Seed 5003 (ordinary, `--rare`): 223.217 CPU seconds.
- Seed 5101 (`--dense --rare`): 251.017 CPU seconds.
- Seed 5201 (`--short-centre`): 214.574 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 4,025,000 (with possible overlap).


## 2026-12-27 · 15:47 UTC · complement search ready

The CRT search matched the ten regions for 91 with 10,328,155 lookups
in 61.56 CPU seconds (cap 420, 2,000,000 KiB). The 206 check is in
progress. Prepared a direct five-pair solver with the shared full and
short pair generators and a 77-site variant of the majority search.
Seed 4006 completed 50,000 ordinary trials with the frequency pivot
in 115.593 CPU seconds, no cover. Same limits as 4001.

## 2026-12-27 · 15:52 UTC · per-batch incidence filter in reflect207

Added a per-batch site-incidence bitset and index permutation in the
non-dense path of [solvers/reflect207.cpp](solvers/reflect207.cpp) so
each trial filters compatible rows and splits `first`/`pool` without
rescanning all batch rows. `--dense` retains its direct-filtering
self-check unchanged.

On the 4-CPU AVX2 Xeon host (seed 1811, 4,096 trials, batch 512,
excluded from search totals), ordinary mode fell from 17.96 to 16.39
CPU seconds (~250 trials/s/CPU) with identical counts (260,393,241
branches, 1,084,308 union hits); `--rare` matched 190,566,339 /
1,247,388 in 18.73 CPU seconds. `make test verify16` and UBSan+ASan
passed.


## 2026-12-27 · 15:53 UTC · save three-pair results

The independent CRT check for 206 matched all 50 supports in
25,790,614 lookups and 168.37 CPU seconds, cap 420. This completes
the three 78-site comparisons. The first completion search checked
57 distinct regions under all three multipliers in 10.04 CPU seconds,
with no cover. The 171 rows of build/five.tsv have SHA-256
e0ca4871b8530c61171f5c7c8c80f2381b67a9ba56f16e66ce0be67e222bafc4.
A separate table check verified that each combination occurs once.

The first 77-site search found 0, 5 and 41 regions up to scaling
for 116, 91 and 206, respectively, in 45.13, 22.30 and 11.98 CPU
seconds. The empty short-116.txt is intentional. All 42 distinct
regions have the expected size and are invariant under the three
multipliers. The 77-site enumeration and the five-pair exclusions
still need independent checks. Caps 300 CPU seconds per process for
these searches and 2,000,000 KiB for all runs. No local jobs active.

## 2026-12-27 · 15:57 UTC · 4-CPU AVX2 reflection wave 3 (200,000 trials)

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host with the per-batch incidence filter (caps: 1,800
CPU seconds, 3,000,000 KiB, 8,192 output blocks per worker), all
negative:

- Seed 5004 (ordinary): 201.891 CPU seconds.
- Seed 5005 (ordinary): 199.161 CPU seconds.
- Seed 5006 (ordinary): 200.579 CPU seconds.
- Seed 5202 (`--short-centre`): 197.968 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 4,275,000 (with possible overlap).

## 2026-12-27 · 16:03 UTC · wave 4 (200,000 trials) and independent five-pair checks

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5007 (ordinary): 209.803 CPU seconds.
- Seed 5008 (ordinary): 210.986 CPU seconds.
- Seed 5009 (ordinary): 210.402 CPU seconds.
- Seed 5203 (`--short-centre`): 207.915 CPU seconds.

Total logged batched trials: 4,475,000 (with possible overlap).

Added the independent five-pair complement verifier
[verifiers/fivepairs207.cpp](verifiers/fivepairs207.cpp) (`make build/checkfivepairs207`),
which generates exceptional 116-pairs and short pairs by unordered sums
and solves complements with MRV site pivoting, union pruning, and hash
lookup for the final pair. Ran both `build/fivepairs207` and
`build/checkfivepairs207` (caps: 300 CPU seconds, 2,000,000 KiB):

- **78-site regions (57 supports, 171 cases):** both ruled out all 171
  cases (13.36 s primary, 24.17 s verifier). Primary SHA-256 matched
  `e0ca4871b8530c61171f5c7c8c80f2381b67a9ba56f16e66ce0be67e222bafc4`.
  All 171 full-candidate counts agreed identically; `checkfivepairs207`
  deduplicated the 2,443,980 expanded `u=116` short pairs to 2,442,462
  distinct supports (1,518 = 66×23 duplicates), reducing the short-pair
  prefix count by 2–4 on 6 `u=116` rows.
- **77-site regions (42 supports, 126 cases):** both ruled out all 126
  cases (8.38 s primary, 10.77 s verifier) with byte-identical output
  (`15ec6d8d18518d2e0c6666a354c4c9c79c522bb720eaad5edfbcd2104e753b2c`).

## 2026-12-27 · 16:08 UTC · independent 77-site CRT checks complete three-pair exclusion

Extended [solvers/threepairs207.cpp](solvers/threepairs207.cpp)
(`build/checkthreepairs207`) with `--short`, normalizing the unique
short pair (from directed differences via `short_pairs`) and checking
all three saved 77-site tables via CRT sign coordinates (caps: 600 CPU
seconds, 2,000,000 KiB per worker):

- `u = 116`: `PASS` — 0 regions, 7,760,879 lookups, 37,030 anchors, 88.40 s.
- `u = 91`: `PASS` — 5 regions, 25,358,188 lookups, 24,831 anchors, 164.21 s.
- `u = 206`: `PASS` — 41 regions, 29,424,823 lookups, 6,483 anchors, 78.56 s.

Together with the 78-site CRT checks and the independent five-pair
complement checks above, all mixed two-involution splits with at most
three minority pairs (25, 26, 51, 52, 77, and 78 sites) are now
independently verified.

## 2026-12-27 · 16:15 UTC · 4-CPU AVX2 reflection wave 5 (200,000 trials)

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5010 (ordinary): 202.212 CPU seconds.
- Seed 5011 (ordinary): 194.025 CPU seconds.
- Seed 5012 (ordinary): 195.969 CPU seconds.
- Seed 5204 (`--short-centre`): 195.635 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 4,675,000 (with possible overlap).

## 2026-12-27 · 16:20 UTC · 4-CPU AVX2 reflection wave 6 (200,000 trials)

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5013 (ordinary): 201.022 CPU seconds.
- Seed 5014 (ordinary): 200.477 CPU seconds.
- Seed 5015 (ordinary): 199.345 CPU seconds.
- Seed 5205 (`--short-centre`): 199.556 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 4,875,000 (with possible overlap).

## 2026-12-27 · 16:25 UTC · 4-CPU AVX2 reflection wave 7 (200,000 trials)

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5016 (ordinary): 206.209 CPU seconds.
- Seed 5017 (ordinary): 205.744 CPU seconds.
- Seed 5018 (ordinary): 207.378 CPU seconds.
- Seed 5206 (`--short-centre`): 202.323 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 5,075,000 (with possible overlap).

## 2026-12-27 · 16:30 UTC · 4-CPU AVX2 reflection wave 8 (200,000 trials)

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5019 (ordinary): 196.922 CPU seconds.
- Seed 5020 (ordinary): 203.542 CPU seconds.
- Seed 5021 (ordinary): 204.247 CPU seconds.
- Seed 5207 (`--short-centre`): 195.714 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 5,275,000 (with possible overlap).

## 2026-12-27 · 16:36 UTC · 4-CPU AVX2 reflection wave 9 (200,000 trials)

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5022 (ordinary): 201.721 CPU seconds.
- Seed 5023 (ordinary): 195.500 CPU seconds.
- Seed 5024 (ordinary): 203.482 CPU seconds.
- Seed 5208 (`--short-centre`): 201.409 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 5,475,000 (with possible overlap).

## 2026-12-27 · 16:41 UTC · 4-CPU AVX2 reflection wave 10 (200,000 trials)

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5025 (ordinary): 194.651 CPU seconds.
- Seed 5026 (ordinary): 196.032 CPU seconds.
- Seed 5027 (ordinary): 202.949 CPU seconds.
- Seed 5209 (`--short-centre`): 203.014 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 5,675,000 (with possible overlap).

## 2026-12-27 · 16:46 UTC · 4-CPU AVX2 reflection wave 11 (200,000 trials)

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5028 (ordinary): 202.569 CPU seconds.
- Seed 5029 (ordinary): 201.637 CPU seconds.
- Seed 5030 (ordinary): 196.385 CPU seconds.
- Seed 5210 (`--short-centre`): 195.929 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 5,875,000 (with possible overlap).

## 2026-12-27 · 16:51 UTC · 4-CPU AVX2 reflection wave 12 (200,000 trials)

Completed four concurrent 50,000-trial runs at batch size 512 on the
4-CPU AVX2 Xeon host (caps: 1,800 CPU seconds, 3,000,000 KiB, 8,192
output blocks per worker), all negative:

- Seed 5031 (ordinary): 195.300 CPU seconds.
- Seed 5032 (ordinary): 202.146 CPU seconds.
- Seed 5033 (ordinary): 201.212 CPU seconds.
- Seed 5211 (`--short-centre`): 202.014 CPU seconds.

Logged in [experiments/reflect207.jsonl](experiments/reflect207.jsonl).
Total logged batched trials: 6,075,000 (with possible overlap).

## 2026-12-27 · 17:19–17:27 UTC · order 207 solved — $M(16) = 209$

Set up conflict-free multi-conversation GitHub coordination
([queue/PLAN.md](queue/PLAN.md), `experiments/claim_slot.sh`,
`experiments/worker207.sh`, `experiments/consolidate207.py`,
`experiments/lead_consolidate.sh`). Five conversations (`slot-5000`,
`slot-6000`, `slot-7000`, `slot-8000`, `slot-9000`) ran concurrently on
disjoint 1,000-seed blocks.

At 17:19 UTC, worker `slot-8000` (4-vCPU Xeon Platinum 8581C,
AVX-512+VBMI+GFNI) found a valid 16-colour Sidon partition of
$\mathbb Z/207$ at **seed `8018`, trial `40,035`** (ordinary reflection
mode, `--rare`, batch size `512`, `branches=1,877,813,218`,
`union_hits=12,372,211`, `cpu_s=49.001`), committed to
`queue/SOLVED_207.tsv` (`9922ba5`).

Consolidated all four worker shards (`slot-6000`: 4,200,000 trials;
`slot-7000`: 1,200,000; `slot-8000`: 3,040,035; `slot-9000`: 1,800,000)
into [experiments/reflect207.jsonl](experiments/reflect207.jsonl), for a
campaign total of **16,315,035** logged batched trials (plus 44,300
unbatched) — matching the first-moment median (~17M trials).

Independent verification of the order-207 certificate (fifteen 13-sets
and one 12-set):

- Unordered sums including doubles: `verifiers/sums.py --through 208 --colours 16` — `PASS 208 certificates`.
- Directed displacements: `build/differences 208 16` — `PASS 208 certificates`.
- Deterministic cross-architecture replay on this AVX2 Xeon host:
  `build/reflect207 8018 40035 512 --rare < build/207.txt` reproduced
  the exact 207-character word byte-for-byte with identical counts
  (`branches=1,877,813,218`, `union_hits=12,372,211`, `cpu_s=182.848`).
- Lean 4.24.0: promoted the certificate to
  [records/cyclic16.tsv](records/cyclic16.tsv), updated
  [lean/Cyclic.lean](lean/Cyclic.lean) (`Cyclic.through208`,
  `Cyclic.sixteen : SizeBound 209 13 → FirstFailure 16 209`) and
  [lean/Bound209.lean](lean/Bound209.lean)
  (`Cyclic.firstFailure16 : FirstFailure 16 209`). `make test verify16 lean lean-search`
  all passed.






## 2026-12-27 · Transition to the 18 by 18 Zarankiewicz problem

The two-page LaTeX paper and PDF are already in paper/ at 288ed26.
Rechecked all 208 positive certificates by modular sums and directed
differences in JavaScript and compared the 207 word to the LaTeX.
No fresh Lean or TeX build in this session.

For the 196 benchmark, all 128 zeros are blocked. There are 3,480
rectangles with a single zero. The recursive deletion search found 296
three-deletion sets counted per eligible zero, involving 72 zeros.
The four-deletion histogram is in queue/z18.md. Independent enumeration
built each zero's rectangles from pairs of triples and tested coverage
by bit masks. Direct enumeration and a join of deletion pairs reproduced
the same counts. Deterministic, single-threaded V8, one benchmark,
no random seeds. No 197 construction or general upper bound claimed.

## 27 December 2026 MST · M3 Pro restart

Clean clone ccf20b5. GNU 16 regression suite passed 20 tests after
Apple Clang failed on legacy _Find_first. Native z18, both 196 checks
and JS four-deletion histogram passed. Positive flex seeds 11056,11057
as in A (90 seconds, .35/.85) reached 12 conflicts in 6682168 and
6682060 steps. C3 (9,3) passes finished with no leaf in 131.68 CPU s.
Prefix repeat gave 28320 and 8 after expansion. Union control at 4,1
matched 89136,420,16. Independent 7,8 in progress.
First proposed global 203 proof in docs/z18.md. The affine check
alone gives equality at 204. Parity then rules out saturation.

## 27 December 2026 MST · Global 200

The first 203 argument suggested testing larger rectangles directly.
The 15 by 11 and 17 by 10 exclusions improved the affine bound to
202, then 201. Deleting a row and a column before enumeration made
the 122 case accessible. Both searches excluded it and both excluded
97 at 17 by 9. See docs/z18.md. C3 (6,3) also completed, 370.49 CPU s,
no leaf in either pass. No new square construction.

## 27 December 2026 MST · Final checks and stop

The stronger extension test removed the seven-row requirement and
excluded every nine-column on a 16 by 11 core of weight 106. Same
core counts 40299/66710, 12.97/51.27 CPU s. Hence Z(16,12)<=114.
The earlier full primary replay passed. Secondary individual exclusions
all completed. A redundant secondary positive search at 105 was stopped
and removed from the driver. Its stored witness passed both checks.

Independent labelled seven-deletion census completed. Largest row-major
one index intervals with boundaries 0,130,152,166,176,184,190,196 had
3861,3165,6684,4354,1730,3824,4774 attempts respectively. Zero valid.
All 28328 deletion sets and associated usable-zero sets agreed exactly
with expanded prefix logs (28320 with eight, 8 with nine). No symmetry
in the second calculation. For each missing cell form every one-hole
rectangle by scanning all row and column quadruples. For uncovered
demands compute possible maxima of covers of size at most t. Branch on
each point p in a pivot demand and take max(p,q) over residual maxima q.
If p finishes the cover, larger maxima are also possible with spare
budget. If no demand remains any next deletion is allowed. Bitwise
thresholding retains choices possible for at least eight zeros, then
recurse strictly downwards. At depth seven check every eight-subset
by column quadruples, including multi-hole conflicts. Earlier prefix
search used row quadruples. The four-deletion control matched as well.

Stopped C3 (6,6) and the 121 pilot with minimum column 10 at wrap-up.
No background work. See NEXT_STEPS.md for the incomplete cases.

## 27 December 2026 MST · Paper replay

Clean fast-forward check. All 20 regression tests passed, make z18 passed.
Ran z18_bound.py separately with each freshly compiled executable. Both
passed all controls and exclusions including 40299/66710 lift visits.
Reviewed mask order, prefix splits, tie comparisons, four-set rollback,
triple loops and degree bounds. Matched all 18 decimal rows in TeX to
the benchmark. Inspected two rendered pages. Rechecked the dated
[table](https://leapsinbounds.org/constants/zarankiewicz-18-4/),
[Collins et al.](https://arxiv.org/abs/1604.01257) listing and
[Bhan et al. v3](https://arxiv.org/abs/2605.01120v3) abstract.
No change to comparison. No global novelty inference.

Weight 121 with minimum column nine excluded twice (2620 and 16855
terminal visits including rejected prefixes, 10.30 and 54.74 user s).
Second method bounds total column excess over minimum by core weight
minus eleven times minimum. It forces size-six rows during restoration
in reverse order. Deterministic, no cutoff. Minimum ten pending.

## 27 December 2026 MST · Excluding 200

Full eleven: 6715 and 17425 core visits, zero possible. Initial packing
test assumed distinct supports, so discarded it and replayed both with
repetition, same results. Minimum nine at 121 previously excluded twice.
Python profile slack minimum 22, independent C++ load excess minimum 2,
1007 lists each. Deterministic, exhaustive, commands in docs/z18.md.
First square-ten experiment (117 visits) also assumed distinct supports,
unused. Flex seeds 11058–11061, 180 seconds each, 7 14 12000 .55,
all stopped at best 12 conflicts. No lower improvement.

## 27 December 2026 MST · Combined replay and construction pilots

All eight jobs in verifiers/z18_199.py passed. Three-page note updated,
compiled and inspected. C3 (6,6) finished both passes without leaves,
489.45 user seconds. For the 197 pass the last nonzero depth was
15 (8 visits). A temporary primary change requiring six rather than
seven 11-supports at weight 199 also left zero of 6715, unverified.

Guided row-quadruple penalty pilot, native Clang C++20 -O3 on
solvers/z18_guided.cpp. Arguments seed, blocks, increment, period, file.
Preliminary 11062 50 3 256 best sampled 39. With incremental checks,
11063–11066 at 10000 blocks, increment 1–4 respectively, period 256,
best 25,26,30,30 (56.6–58.5 s). No construction. Full recount every
16 iterations and on each saved best, including transposed best.

## 27 December 2026 MST · Stronger local cap

Both square-11 codes with four required selections, repetitions allowed,
returned zero possible (6715/17425), excluding degree-11 load 112 for
any weight at least 197. See docs/z18.md. Deterministic. Optional direct
minimum-ten enumerator started using the pair bound there.

Native Clang C++20 -O3 solvers/z18_sym.cpp, seed, trace, iterations,
output path. At zero iterations the program runs a 1000-step delta test
against direct counts (11067 trace 11 passed). Six million iterations
each, seeds 11068–11072 at traces 5,7,9,11,13 gave 14,14,14,16,16
conflicts in 114,133,150,167,183 wall s. An iteration may stay put.

## 27 December 2026 MST · Smaller traces and legal line sampling

Six million fixed-trace iterations each at seeds 11073–11076, traces
3,1,3,1 all best 14, 78–95 s. Native Clang -O3 C++20 z18_walk.cpp
replaces a line in either orientation by a legal one up to two below
maximum size. Starting at the benchmark, pilot 11077 2000 iterations
ended at 186, then 11078–11080 500000 each ended 187,187,186
(70–71 seconds each), no improvement. The starting weight counts
towards the observed best. Arguments seed steps benchmark output.

Stopped the unused distinct-support secondary square-ten pilot after
about 13 CPU minutes. Added optional branch selection and candidate
availability bounds to the direct 121 check. Unsplit original still
running separately. Began independent seven-deletion replay.

## 27 December 2026 MST · Exact rectangle

Minimum ten at 121 excluded for all seven marked cases (52.04,
30.55,44.01,43.27,24.46,26.39,24.01 user seconds) and independently
for the two unmarked intersection sizes (11.04,56.72 s). Deterministic.
Retired old more/restore 10 and pre-pruning regular runs at about
20,20,9 CPU minutes. No inference from interruptions.

Temporary fixed-margin row-switch annealing (seed 120, 100 restarts
of 200000 proposals, columns all tens) stalled at excess two. Instead
enumerate weight 112 as for minimum nine, restore eight with no forced
rows and no forced-triple prune. Tenth terminal visit gave weight 120.
Saved masks independently checked: max triple intersection three and
max quadruple multiplicity two. This also yields the parity proof.

## 27 December 2026 MST · Four-page proof

Combined driver passed all 17 jobs, including four-selection square
tests and both derivations of 199. The new 120 example was inserted
during the run and checked separately in both directions against the
printed masks. Inspected rendered changes on pages 1 and 4. Extension
of this example ruled out by the any-eleven argument in docs/z18.md.
Exploratory 16 by 10 found weights 99 and 100 (build/rect, 9.75 and
0.48 user seconds). Not used as bounds. Testing two compatible size-11
selections on weight-105 cores with width ten, no result assumed.

## 27 December 2026 MST · Ten neighbours

Both rectangular codes exclude (16,10,101). A weight 100 example
is the first sixteen masks of the saved (17,10,105) example. Both new
ten-neighbour programs exhaust 105 with zero large supports across
117 visits (14.30/21.55 user s). Earlier primary two-selection
pilot also passed (125.34 s); slower pilot variants retired.
At 104 A visited 97560,4,0,0 terminal cores by maximum degree
7,8,9,10 (209.53,11.48,0.36,<0.01 CPU s). 62773 had support but
none packed five units of excess. B confirmed degrees 8 through 10.
Degree 7 pending. No exclusion at weight 199 claimed yet.

## 27 December 2026 MST · Replay and 104

Exact match on expanded seven-deletion census again: 28320 with eight
eligible holes and 8 with nine. Parallel ranges [0,128), [152,166),
[166,176), [176,184), [184,192) gave 3804,6684,4354,1730,4530 attempts
and no valid result. For [128,152) and [192,196) retained the completed
blocks of the original serial run (7282 output lines, no witness) before
stopping overlapping work. Combined logs matched exactly.

B at 104, largest row seven: 86184 terminal visits, 52143 with a support,
zero packs, 272.36 user seconds. Hence every ten neighbours at weight
199 have load at most 103. A and B width-eleven extensions started;
112 controls 6715 and 3987 visits. Width twelve first pilot discarded
because a prefix mask was shifted instead of the row. Corrected first
level has exactly one choice. Restarted all cases, including a separate
four-set implementation. Earlier proofs unaffected.

## 27 December 2026 MST · Reduced dependencies

After the interruption all eight active local searches survived.
The proposed 198 bound needs only the width-eleven pack in addition
to the completed checks. Two conditional arithmetic arguments in
docs/z18.md and verifiers/z18_198.py. Arithmetic passed independently
of uncompleted searches. No claim yet. Width twelve runs remain useful
for local constraints.

## 27 December 2026 MST · Width-eleven secondary replay

Both width-eleven runs finished maximum sizes 8 through 11 with no
pack. A/B core visits respectively 1317056/1316680, 0/0, 12/12, 0/0.
B at maximum seven used a maximal first-row intersection list and
three bitsets of occupied triples. Clean replay agreed exactly with
the corrected prototype (3041443 visits, 2876852 with large supports,
no pack, 208.97 CPU s). Discarded an earlier pilot with unsafe shifts
for unused masks. At eight, old and new B outputs matched exactly.
A at seven still pending. Enumeration-only A counted 22406262 visits
(276.66 CPU s); that count alone says nothing about completions.

## 27 December 2026 MST · Metal on M3 Pro

The sandbox exposed no device. Direct local Metal runtime compilation
worked on the 14-core GPU. Seed 11081, 24 chains, 128 test steps:
all 98304 candidate deltas matched full counts and every step matched
the CPU. Seed 11082 at 1024 chains x 1024 steps (period 1024) produced
byte-identical final states, 0.1322 wall seconds in the GPU loop versus
13.1574 on one CPU thread, excluding setup and final recount. Best 26.
Seed 11083, 8192 x 65536 (period 8192), 62.01 wall seconds, best 12.
The GPU best has 112 and 110 disjoint quadruples on its two sides;
counts with empty intersection for 11059 were 107 and 109, and the
other three recent CPU flex bests have different degree lists. Hence
no match even up to transposition. Stopped redundant graph isomorphism
comparison. No improvement. Replay in docs/z18.md.

## 27 December 2026 MST · Weight 199 excluded — 196 <= z(18,18;4,4) <= 198

Clean end-to-end replay of `python3 verifiers/z18_198.py` from freshly
compiled `build/rect`, `build/rect2`, `build/ten`, `build/ten2`,
`build/eleven`, and `build/eleven2` passed all 14 checks (`PASS additional
198 checks (requires z18_199.py)`):

- `rect`/`rect2 (16,10,101)`: excluded (0.76 s / 0.84 s).
- `ten`/`ten2 (105,0)`: excluded, 117 cores, 0 supports (15.04 s / 22.36 s).
- `eleven`/`eleven2 (111,9..11)`: excluded, 0/12/0 supports (<0.2 s).
- `eleven`/`eleven2 (111,8)`: excluded, 1,317,056 / 1,316,680 visits,
  1,257,645 / 1,257,197 supports (120.23 s / 165.52 s).
- `eleven`/`eleven2 (111,7)`: excluded, 22,406,262 / 3,041,443 visits,
  21,516,868 / 2,876,852 supports (1644.54 s / 243.79 s).

Combined with the prerequisite `verifiers/z18_199.py` bounds and the
arithmetic check in `verifiers/z18_198.py`, this establishes
**196 <= z(18,18;4,4) <= 198** by two independent implementations.
Updated `README.md`, `RESULTS.md`, `docs/z18.md`, `NEXT_STEPS.md`, and
`paper/z18.tex`.

### Metal GPU v2/v3 and multi-threaded CPU speedups

- Added `spread` degree-cost option to `solvers/z18_gpu.metal`/`z18_gpu.mm`,
  verified by step-level (`11087`) and full-trajectory (`11088`, 0.134 s GPU
  vs 14.46 s CPU) parity checks. Seed `11089` (16384x131072, period 65536,
  spread 0, 226.6 s) and `11090` (spread 24, 227.8 s) both reached best 12.
- Built cooperative 32-lane Metal GPU v2 (`solvers/z18_gpu2.metal`/`.mm`)
  evaluating all ~96 moves per line; passed `11091`/`11092` parity (0.079 s
  GPU vs 4.44 s CPU) and cut `11093` (8192x65536) from 62.01 s to 31.22 s
  (best 12). Seed `11095` (32768x131072, period 65536, 263.2 s) reached best 12.
- Built balanced triple-table Metal GPU v3 (`solvers/z18_gpu3.metal`/`.mm`),
  passing byte-identical parity with v2 and cutting `11093` to 22.13 s GPU /
  24.28 s wall (~2.33B moves/s, 8.4x move throughput vs v1).
- Multi-threaded `eleven_mt` (8 threads, depth-4 split) reproduced `eleven
  111 7` counts identically in 5m49s vs 24m33s.

## 27 December 2026 MST · GPU v4 and stronger local bounds for 197/198

- **Metal GPU v4** (`solvers/z18_gpu4.metal`/`.mm`): parallel SIMD
  prefix-popcount bit extraction (eliminating the serial 18-bit loop and
  one threadgroup barrier per step), larger batch size, plus `mode=1`
  (diverse per-chain quadratic/cubic cooling, `gap<=6`, optional
  perturbed-196 init). Passed exact CPU–GPU parity (`11091`, `11097`,
  `11092`). Cut `11093` (8192x65536) to **20.12 s GPU / 20.18 s wall**
  (~2.55B moves/s, 3.07x faster per step and 9.2x move throughput vs v1).
- **Stronger local bounds (independently verified by both A and B)**:
  - $E \ge 197$: load 111 on 11 neighbours (excess >= 5) excluded across
    degrees 7–11 by both `eleven_mt` (22,406,262 / 1,317,056 / 0 / 12 / 0)
    and `pilot_eleven197` (3,041,443 / 1,316,680 / 0 / 12 / 0).
  - $E \ge 198$: load 104 on 10 neighbours (excess >= 4) excluded across
    degrees 7–10 by both `pilot_ten198` (97,560 / 4 / 0 / 0) and
    `pilot_ten198_B` (86,184 / 4 / 0 / 0).
- **10-thread `twelve_mt`** confirmed `q=4, 3, 2` have zero 17x12
  weight-120 cores with all columns of size 10 (1.28 s, 11.43 s, 3m49s
  vs 17m21s single-threaded); `q=1` running.

## 27 December 2026 MST · All 17x12 weight-120 regular cores excluded (q=1..9)

Both `solvers/z18_twelve_mt.cpp` (A) and `verifiers/z18_twelve_mt.cpp` (B)
ran 10-thread exhaustive searches and returned `NO_CORE` for every
$q \in \{1,\dots,9\}$ (17x12, weight 120, all 12 columns of size 10,
row sizes $q$ eights, $18-2q$ sevens, $q-1$ sixes):

- `q=1`: A 2.03 s (depth-15: 29, depths 16-17: 0); B 27.96 s (depth-15: 29, depths 16-17: 0).
- `q=2`: A 3m49s (depth-15: 24, depths 16-17: 0); B 7m36s (depth-15: 26, depths 16-17: 0).
- `q=3`: A 11.43 s (depth-13: 4250, depths 14-17: 0); B 41.06 s (depth-13: 4238, depths 14-17: 0).
- `q=4`: A 1.28 s (depth-12: 1670, depths 13-17: 0); B 5.22 s (depth-12: 1639, depths 13-17: 0).
- `q=5..9`: both `NO_CORE` (<1 s each).

Hence for **any $E \ge 197$**, $P(12) \le 119$ and $P(13) \le 128$.
For **any $E = 198$ square**, every vertex has degree in $\{10,11,12\}$
with exact loads $(103, 110, 119)$, and both sides have the identical
degree sequence $[10^k, 11^{18-2k}, 12^k]$ for
$k \in \{0, 3, 4, 5, 6, 7, 8, 9\}$ ($k=1,2$ ruled out since each
10-vertex needs $n_{12}(v)-n_{10}(v)=3$).

### Metal GPU v4 charging speed & CPU probes
- `gpu197v4` seed `11101` (16384x524288, period 262144, mode 1, gap<=6):
  304.48 s GPU / 308.42 s wall (**28.21M chain-steps/s**, **29.93M**
  steady-state, +12-14% off low-power mode), best 12.
- CPU probes: 11-regular 18x18 (`build/reg11`, 3 seeds, 200k steps)
  best 32; transpose-symmetric SA (`build/sym196`, 30M steps in 5.3 s)
  best 17 at 196 and 22 at 197.


## 2026-12-28 · 05:20–06:22 UTC · 70-minute M3 Pro CPU+GPU push on $z(18,18;4,4)$

- **Upper bound ($E = 198$ degree-12 load-119 cores, Solver A)**:
  - Discovered exact $K_{3,3}$-free column decomposition for `first = 7` (all 17 rows size 7): placing a size-11 column in bit 11 forces the 11 rows with bit 11 = 1 to be a $K_{3,3}$-free $11\times11$ matrix (rows size 6, pair $\le 4$ — only 306,838 total!). Excluded ALL `c11 >= 1` (`c9 = 2..6`) in 16.8 s (`429,384` cores, `0` packs of excess $\ge 7$, `solvers/z18_119_first7_col11.cpp`).
  - With incremental `pool7` pruning, excluded `c11 == 0` (`c9 = 1, c10 = 11`) in 4m23.9s (`9,704,422` $10\times11$ submatrices, `127,395` cores, `0` packs, `solvers/z18_119_first7_col10.cpp`). Combined with `pair >= 6` (7.1 s, `0` leaves, `solvers/z18_119_first7_pair6.cpp`), `first = 7` is completely excluded on Solver A.
  - Caught and fixed `d >= 5` → exact `d >= 4` in `solvers/z18_119_d4.cpp`: re-excluded `first = 12, 11, 10` (0.32 s, `0` leaves) and `first = 9` (1m12.7s, `1,473` cores, `0` packs). Only `first = 8` (`2,632` depth-4 tasks) remains to eliminate all degree-12 vertices at $E = 198$.
  - Wrote independent reverse-order Verifier B (`verifiers/z18_119_first7_B.cpp`, `verifiers/z18_119_d4_B.cpp`); stopped at wrap-up before completion.
- **Lower bound (Metal GPU, all `PASS final recount`)**:
  - Swept 9 new $K_4 / S_3 / C_3$ quotient groups at 197 (`k4_a` 18, `k4_b` 24, `k4_c` 38, `k4_d` 20, `s3_66321` 18, `s3_633321` 22, `s3_663111` 42, `s3_662211` 42, `z3_3_6` 27) plus `k4_bench 198` (24).
  - Built exact degree-preserving 2×2-switch Metal GPU solver (`solvers/z18_gpu_deg.metal`/`.mm`, ~19.4M steps/s) using $\Delta K_{4,4}(\text{switch } r_1, r_2, c_1, c_2) = \Delta_{r_1\setminus\{r_2\}}(c_1\to c_2) + \Delta_{r_2\setminus\{r_1\}}(c_2\to c_1)$. Ran `196_b` (22), `197_a` (`[10^1,11^{17}]`, **12** across 32,768×262,144), `197_b` (24), `197_c` (27), and `reg11` (`[11^{18}]`, $W=198$, **17** — best weight-198 score achieved to date).

## 2026-12-28 · Linux CPU restart and regular edge anchor

At maximum eight, A completed [0,500) of 2,632 tasks with zero
leaves, 204.14 user seconds, CPU cap 1,200, memory 2,000,000 KiB.
B confirmed zero leaves at maxima 12, 11 and 10 over 1, 43 and
407 tasks respectively. Maximum nine is still running, CPU cap 900.
The reference versus buffer-reuse control on [0,100) at maximum
eight preserved all counts but took 3.71 vs 4.44 user seconds.
A padded 16-word SIMD variant took 5.72 user seconds. Keep the
reference pending hard-range timing.

For an 11-regular candidate use an edge to expose a 10 by 10
K3,3-free block of weight 56 through 62. The first enumeration
found no profiles at 61 or 62 and found at least one at each
of 59 and 60. The smaller weights and independent triple-count
check are active. See docs/z18.md for the proof and NEXT_STEPS.md
for caps and replay.

## 2026-12-28 · Edge anchor upper bound verified

The column-triple checker excluded 91 profiles at weight 61 and
10 at 62 independently. The row-intersection search with its
pre-filter excluded 86 and six, respectively. At 60, 59 and 58
the first solver found 1, 1 and 10 feasible profile pairs among
683, 2,415 and 5,778. Full enumeration of the first two weights
gave 2 and 10 ordered representatives. Direct triple counts
verified all twelve blocks. These are blocks, with no square
completion found. Strip enumeration tests one side at a time.
Older strip prototypes stopped to leave CPU time for the cached
version, exact checks and the long reference runs.

## 2026-12-28 · Two degree profiles excluded by parity

All vertices in a weight-198 candidate have an odd number of
degree-11 neighbours. For k=9 there are none. For k=8 all 18
vertices on one side would meet one of the two degree-11 vertices
on the other side, accounting for 18 of their 22 incidences.
The independent integer totals check agreed and returned
k = 0, 3, 4, 5, 6, 7. No change to the bound 196–198.

Started a whole-square Boolean encoding of the two 60-one corners,
using exact margins and limits on both row and column quadruples.
Wall limit 120 seconds per check, 350 CPU seconds and 2,000,000 KiB
per process. Await results.

## 2026-12-28 · Canonical ranges and performance controls

A full depth-four prefix canonicalization keeps 1,233 of 2,632
maximum-eight tasks. An independent Python orbit key calculation
confirmed this count. The earlier single-swap rule kept 1,244,
including the minimum of every class. A bounded single-swap
run on [500,1000) is underway in 50-task blocks. Original task
numbers are unchanged and the full variant emits per-task counts.

Two prototypes replayed the already covered [210,220) range.
The wide-mask version took 78.90 user seconds and an early
outside-12 feasibility filter took 78.89 user seconds. Both
exhausted ten tasks with zero leaves. Neither variant is enabled.
The lightweight buffer-reuse comparison was interrupted.

Regular weight-57 first search: 37 feasible degree profile pairs
out of 11,026. Results at 56 are pending. The first full-corner
Z3 attempt timed out. The QF_FD configuration is also running.

## 2026-12-28 · The middle block when k is seven

The degree-11 block has margins (3,1,1,1) or (3,3,3,1), two
types each. With independently sorted outer degree classes, its
four incident strips have four or ten types each respectively.
The explicit Python enumeration confirmed the analytical counts.
This gives at most 20,512 partial matrices before the outer
14 by 14 block. No exclusions from completion yet.

The maximum-eight single-swap search exhausted [500,700), with
49 selected tasks and 40 leaves, all in [500,550), no pack. The
exact prefix check replayed [0,100), 77 selected, zero leaves.
Full-margin Z3 returned unknown at both weight-60 corners on
default settings (120 seconds per check). QF_FD is still active.

## 2026-12-28 · Full profile screen and resumable verification

At corner weight 56, the first search found 147 viable profile
pairs out of 18,336. This completes the first existence screen
at weights 56 through 62. This screen stops at one block for
each profile pair, so these totals are not block counts. The
finite-domain solver ran both weight-60 square completions to
their 120-second wall limits with status unknown.

The k=7 Boolean model uses the exact margins and degree-class
load equations, with either the four middle rows and columns
alone fixed at their 4 by 4 intersection or their incident
strips supplied as well. Small four-by-four SAT and forbidden
controls passed in default and finite-domain configurations.
Fixed strips passed direct margin and symmetry checks. Indices
0 and 2 are running on the less restrictive middle-block model.
Timeouts are recorded as unknown. make z18 passed the
6000-update control and both benchmark verifiers.

Added half-open ranges and receipts for the independent
load-119 reverse search. Verifier B for first=7 is queued as
modes 1, 2 and 0, one CPU, each capped at 900 CPU seconds
and 2,000,000 KiB.

## 2026-12-28 · The two 60-one blocks have valid strips

The Boolean strip solver sampled 128 strips in each orientation
for each of two corners, and direct checks verified all 512.
Two particular two-strip choices were UNSAT in the full model and
rejected by the independent 7 by 7 join. The one-strip solver
exhausted completions for all 256 sampled right strips at weight
198. It enumerates candidates from the complement of the anchor
column, using exact row and column deficits. No full square.
The same sample is running with a single deficit on each side for
weight 197, CPU cap 500 seconds, 2,000,000 KiB.

Stopped the unsharded B maximum-nine run after about 950 seconds
reported by ps, with no finished summary and no exclusion claimed.
The sharded replacement replayed the 12, 11 and 10 controls.

## 2026-12-28 · Faster sampled 197 completions

All 256 saved right strips at weight 60 gave no weight-197 solution
using the degree-ten-row-first search in 33.332 user seconds.
With cached compatibility and marginal pruning, the same inputs
took 23.024 user seconds. Putting the degree-ten row last cut this
to 0.039 user seconds. Same outcomes on all 256. The last method
also rejected the first 1,500 strips of the enlarged run at both
197 and 198 in 0.316 and 0.309 user seconds. The first 1,296
constitute all right strips for corner index zero according to the
SAT enumeration. Index one is active. The independent native
strip count is also active. Negative samples do not settle 197.

Verifier B completed [0,550) at maximum nine with 526
column-feasible leaves. Started [550,1200) in batches of 50.
The weight-58 construction sample has ten independently checked
corner witnesses. Both k=7 Boolean runs ended unknown. Started
the k=3 case from its forced degree-10 and degree-12 blocks.

## 2026-12-28 · Completed regular blocks at weights 59 and 60

The row-based strip checker and Boolean strip enumeration agreed
on the exact sets: 386 for the representative at 59 and 1,296
for each of the two representatives at 60. Checked explicit
permutation maps: all ten 59 corners are isomorphic, as are both
60 corners. The native row checker took 0.046 and 0.135 user
seconds for the stored lists at 59 and 60, respectively.

The two completion searches independently rejected all 386 and
2,592 strips at 198. The column-quadruple verifier took 0.873 and
4.426 user seconds, cap 360 and 2,000,000 KiB. The ordinary search
also found no weight-197 one-defect completion for those inputs.
This only treats strips obeying the heaviest-edge restriction.
Corner enumeration by an independent triple counter is active.

A completed [700,750) range consumed 622.38 user seconds and
found 1,058 leaves, including 224 with a 12-support, no pack.
The completed B9 range reached 950, with 598 column-feasible
leaves, no pack. Further ranges are in flight.

## 2026-12-28 · The first 58-one block exclusion

The second corner program matched the complete 59 and 60 ordered
lists byte for byte, in 6.897 and 0.854 user seconds respectively.
At 58 the first profile screen had ten viable profiles. Exhaustive
enumeration on those profiles gave 179 blocks in 3.150 user
seconds and direct maps grouped them into 47 types. Replay with
verifiers/z18_edge_group.py. The independent program remains
active on all 5,778 profiles.

The row-based strip enumerator completed all 47 in 3.146 user
seconds, finding 13,160 strips. Native completion rejected all
of them in 4.721 user seconds at 198 and 6.370 user seconds at
one-defect weight 197. Both completion runs had cap 420 CPU
seconds and 2,000,000 KiB. Independent strip and completion
checks are active. This exclusion is provisional until both
finish. Started all-block enumeration at 57 and 56 on the
37 and 147 feasible profiles from the first screen.

## 2026-12-28 · Heaviest-edge degree budgets

At weight 56 the convex degree budget reduces the full profile
list from 18,336 to 253 and the viable-profile list from 147 to
132. At 57 it gives 3,240 out of 11,026 while retaining all 37
viable profiles. The budget and per-edge bound were also tested
on the 58 strip list, which reproduced all 13,160 entries
byte for byte. That heavier variant took 4.835 vs 3.146 user
seconds, so it is enabled only at weight 56.

The second corner program matched all 179 weight-58 blocks.
Weight 57 has 10,559 ordered blocks from the first viable profiles,
reduced to 835 classes. One strip run is active. Filtered weight-56
profile enumeration and independent replay of the 121 negative
profiles are also in flight. A range [750,800) completed with eight
leaves and no pack. The B9 completed ranges reached 1,050 out of
1,896 with no pack. The k=3 Boolean run returned unknown.

## 2026-12-28 · Recover completed Linux searches

The restored workspace has completed dual checks at corner weight
58. Both strip enumerations produced the exact same 13,160 supports
up to column order, and both full-completion searches excluded
every support. For 57 the independent corner enumerator reproduced
all 10,559 ordered blocks and the first strip checker completed
60,872 strips across 835 representatives. The completion checks run
on those stored strips. For 56, 826,489 blocks are in the complete
132-profile list. The other 121 filtered profiles had zero blocks
in the independent run. Grouping the 56 list is active.

Recovered A8 coverage through task 999 and B9 through task 1199
without any pack. B at first=7, mode 1, excluded the case with an
11-column in 295.951 user seconds (717,623 first-phase matrices,
1,017,043 leaves). Mode 2 stopped after 1,059.599 reported user
seconds without a verdict. Raw summaries under experiments/z18/.

## 2026-12-28 · Dual weight-57 completion and faster strip traversal

Both exact completion algorithms exhausted 60,872 right strips
from the 835 weight-57 representatives. The first took 24.297 user
seconds and the independent verifier 234.599. The one-defect 197
variant took 31.915 user seconds, also negative. Started a second
traversal from transposed corners. Caps 900 CPU seconds and
2,000,000 KiB for this batch. No global change to the 196–198 bound.

The fixed-margin strip variant expanded many more nodes than the
original order and was abandoned. The combination of original
budget bounds and static row ordering reduced the 128-corner test
from 1,373,139 to 559,287 nodes and 1.840 to 0.458 user seconds,
all zero. The pair budget is exact for 198 but slower on the
control (556,372 nodes, 0.591 seconds reordered), so remains optional.
A new representative edge argument reduces 253 degree-profile pairs
to 157, although it eliminates few ordered corners. Started
weight-56 strip queues and Verifier B9 [1200,1500).

## 2026-12-28 · Weight-56 data and two ordered strip queues

The final weight-57 grouping was 2,010 representatives. The 835
count in earlier notes was a partial file observed during grouping.
The 60,872 right strips and 30,322 transposed strips cover the
final list. Both exact right completions and the transposed
completion found no square at 198. The transposed strip and
completion controls took 24.126 and 13.889 user seconds.

Weight-56 grouping took 365.745 user seconds and yielded 146,688
representatives from the full 826,489 blocks. The first 2,048
produced 1,005 strips, and neither weight produced a completion.
Added compressed representatives and a bounded shard driver.
Active ranges [2048,8192) and [8192,16384). The experiments use
no GPU. Recovered B9 receipts 1200 through 1206 with zero leaves.

Restored the row-order routine that was inadvertently omitted
when discarding the slower fixed-margin prototype. The new
checkout rebuilds and runs the same row-order search used in the
recorded timing controls.

## 2026-12-28 · Strip orientation and the dense load-119 corner

At weight 56, choosing the tighter orientation cut one 1,024-corner
control from 26.176 to 3.315 user seconds and from 310 strips to
zero. A degree-profile assignment count provides a second score:
on a different 1,024-corner control it took 3.158 versus 3.302
user seconds for the simpler score. This changes only orientation.
Completed ranges and strip counts are in edge56-ranges.tsv. Two
bounded oriented queues are running with 1,200 CPU seconds and
2,100,000 KiB per process.

In a maximum-eight load-119 core, the average across the twelve
selected-column corners is at least 59.5. Height nine cannot
reach 60. The direct column-triple count and transposed row search
exhausted the twelve height-nine profiles in 0.078 and 0.144 user
seconds. Thus a heavy corner is at height ten or eleven. A
height-ten screen at 64 and above is in flight.

- 2026-12-28. The weight-56 primary search has covered 104,448
  representatives and enumerated 33,449 strips. Both completion
  attempts remain negative. A column-based strip verifier gives
  1,296 strips on each weight-60 control and agrees on the first
  2,048 weight-56 representatives. A larger comparison is running.
  For the maximum-eight load-119 core, a ten-row corner has
  weight at most 66 and, at weight at least 64, maximum column
  degree seven. The local filter leaves 377 profiles of weight 64
  through 66.

- 2026-12-28. The independent strip verifier matched all per-corner
  counts in the 104,448-representative weight-56 snapshot and all 310
  strips in an exact-list control. The nonregular split by six
  common columns excludes tasks [0,50) of 327 for the (8,8) anchor
  pair. This branch uses the 42 residual marks required in the six
  common columns. The independent regular completion and (8,8)
  tail are active.

- 2026-12-28. Weight-56 receipts cover [0,129024). Exact strip
  lists matched on 121,856 representatives with 36,120 strips.
  The independent completion computation on 33,449 strips
  returned no square. Also excluded height-ten load-119 corners
  with weight at least 64 by two enumerations and an independent
  bound on the remaining seven rows. The height-eleven heavy
  profile search and both overlap-anchored branches continue.

- 2026-12-28. The signed load identities show that the number of
  degree-12 to degree-12 edges is the number of degree-10 to
  degree-10 edges plus 2k. It suffices to use a load-119 core with
  at least two columns of size eleven. This filter keeps existing
  task indices. For the regular independent completion check,
  precomputed quadruple bitsets give the same search node counts
  on a 3,000-strip control. The optimized verifier is checking
  another 57,369 strips.

- 2026-12-28. The maximum-eight core search excludes both
  size-eight rows sharing six columns, all 327 tasks with zero
  leaves. The (6,6) case with two size-eleven columns is also
  empty. The five-intersection (8,8) test on tasks [0,70)
  returned 72 cores, 18 having a size-twelve support, and zero
  packs. Started the other overlap branches and added fixed
  profiles split by a size-eleven column. Regular primary
  receipts cover the first 136,192 representatives.

- 2026-12-28. Mapping row masks between the two task tables
  reuses 169 previously covered canonical minimum prefixes.
  The first remaining intersection-at-most-five task is 369.
  A degree-12--degree-12 corner has line sizes 3--7 and weight
  at least 63, using the exact 45-mark bound on each wing from
  the triple unions of its zero sets. At corner weight 63
  each wing has column profile (8,8,8,7,7,7). The direct
  intersection check found no corner of weights 70--73 in all
  129 mutual profiles up to transposition.

- 2026-12-28. Wing-first verification excludes all 153 ordered
  wings at edge weight 63. At weight 64, all 499 wing classes
  produced 195 valid strips and 172 row lists, none of which can
  furnish a load-119 core in either completion checker.
  The transposed intersection and column-triple checks excluded
  all 129 mutual profiles of weights 70--73. The wing search at
  65 and the corner searches at 68 and 69 are active.

- 2026-12-28. Finished the primary weight-56 strip and completion
  campaign. The last two shards yielded 6,547 and 693 strips with
  no regular or one-defect completion. The receipts now cover
  all 146,688 representatives and 192,255 strips.

- 2026-12-28. Excluded weight 69 at a degree-12 edge. Two modes
  matched all 225 ordered profiles and emitted the same two corners.
  A direct check bounded each outside row by six, and the
  four-column capacity check also rejected both extensions.

- 2026-12-28. Completed the independent regular weight-56 check.
  The final eight shards supplied 45,598 strips. Their totals
  match the primary search, and the last two strip lists match
  exactly. The independent completion check found no square
  in any of the 192,255 strips across all shards.

- 2026-12-28. Excluded weight 68 at a degree-12 edge. The packed
  and column-triple searches matched all 107 oriented profiles
  and all 92 ordered corners. Both core completion checks
  rejected every corner.

- 2026-12-28. Excluded weight 67 using the packed enumeration of
  all 211 oriented profiles. Two completion searches agreed on
  20 cores across the 3,711 corners. Both packing checks rejected
  the required excess of seven. The column-triple replay of the
  corner enumeration continues.

- 2026-12-28. The independent weight-67 corner replay matched
  all 211 profile receipts and all 3,711 corners byte for byte.
  The weight-66 packed enumeration found 334,037 corners. The
  first 200,000 produced 13 load-119 cores and zero packs in
  the original completion solver.

- 2026-12-28. Excluded weight 66 using all 343 oriented profiles.
  The two core searches agreed per corner on 18,454 completions
  and 5,848 with a size-twelve support. Both packing checks
  rejected them all.

- 2026-12-28. Finished all 9,424 weight-65 wings. The 1,931 strips
  gave 1,379 distinct corner row lists and 19 raw cores. Both
  packing checks returned zero packs. Combined with the regular
  and other edge-weight exclusions, the upper bound is now 197.
  Both lower-bound checks passed on the 196-one matrix.

- 2026-12-28. The column-triple replay matched the full weight-66
  corner enumeration byte for byte. The earlier wing generator
  also reproduced all 9,424 weight-43 wing representatives in
  the same order.

- 2026-12-28. Started weight-197 construction and obstruction work.
  Four CPU runs of 120 seconds found no witness. Independently
  recounted the best result at 197 marks and 12 rectangles.
  Both width-ten checks excluded load 105 at weight 197, with
  117 leaves each and no admissible outside support.

- Weight 197 and load 104. Both enumerators excluded maximum
  row sizes eight through ten. The first core with maximum row
  size seven passed the excess-three relaxation. Its unique
  three-column packing leaves no admissible column of size ten.

- Finished both maximum-seven enumerations at load 104. They
  returned 194 and 190 ordered packing survivors. Two direct
  completion checks rejected both sets. At weight 197 the
  ten-neighbour cap is now 103. Both preliminary checks for
  load 103 excluded maximum row sizes eight through ten.

- Started both maximum-seven enumerations at load 103. Of
  their first 120 and 60 cores, every one had an outside
  excess bound of four and no completion. The new support
  solver also matched all 194 negative primary controls at 104.

- Checked mixed-line SAT repairs and exact three-line redistribution
  at weight 197. The SAT controls accepted the 196 benchmark and
  rejected any strict extension containing all its ones. The
  three-line sweep found no improving move from the 12-rectangle
  start, and the subsequent walk did not improve its score.

- Used the odd slack on each side to exclude degree sixteen.
  It forces five degree-twelve vertices to share all six
  degree-ten neighbours, contradicting avoidance.

- Replayed the width-eleven checks after correcting the minimum-column
  filter's fixed-prefix counts. Both enumerators agreed on the
  exclusions at maximum row sizes nine through eleven. Added a
  positive prefix regression test. The general outside-column solver
  also checked the 18,493 saved load-119 cores at target 197.

- 2026-12-29. Exhausted all two-, three-, four- and five-line
  replacement groups of the 196-one benchmark, on either axis.
  The capacity and row-intersection solvers both ruled out a
  gain of one mark. Both passed a weight-196 positive control.
  The six-line primary search is active. Free-run seed 15002
  finished 390,028,800 steps and gave no improvement.

- 2026-12-29. Both checkers finished all 37,128 six-line
  replacement groups without a 197-one extension. One exact
  mixed-block check exhausted 324 one-row/one-column groups
  and 5,508 groups with two rows and one column in either
  orientation. The five-line 196 search found no distinct
  repaired row multiset. The integer degree-class screen
  excluded 364 of 499 maximum-15 profile pairs. Started a
  stronger degree-union test on the remaining 135 pairs.
  Also started the good-column near-regular corner search,
  with a two-check exclusion of 9-by-10 corners at 56 or more.

- 2026-12-29. Both near-regular checks exclude corner weights
  58 through 62. The two algorithms gave exactly 235 ordered
  corners at 58, 59 after grouping, with 13,208 strips and
  zero completions. The rewritten independent defect
  checker uses a required full-row pivot and ran the 60-mark
  check in 0.110 user seconds. Added the good-column penalty
  reduction at 56, a compiled canonical grouper, and a
  replay driver. The unindexed width-eleven maximum-eight
  run ended without a verdict. Its indexed [0,30) prefix
  finished with 393,244 leaves and no pack.

- 2026-12-29. The compiled exact grouper processed the
  532,686-corner weight-56 prefix in 1.924 user seconds and
  found 101,042 representatives. Both groupers produced
  the same ordered representatives on a 20,000-corner control.
  The two strip modes now include a four-row capacity replay
  for the faster column campaign. The row lookahead preserved
  both 512-corner strip controls and cut the first node count
  from 22,184,778 to 13,873,654. The [30,60) width-eleven batch
  finished with 63,689 leaves and no packs. The weight-56
  and weight-57 strip receipts and their indexed tables are
  saved in the repository.

- 2026-12-29. The 57-mark near-regular branch is empty. Two
  corner algorithms give 15,742 ordered lists, certified
  permutations give 2,982 representatives, two strip
  algorithms agree on 61,624 strips, and two completion
  algorithms reject every strip. Checked the maps for all
  532,686 inputs of the weight-56 prefix. The seven-line
  benchmark repair and a fixed-profile SAT pilot are active.

- 2026-12-29. The reduced weight-56 packed enumeration finished
  with 1,216,578 ordered corners and 231,855 permutation
  classes. Verified every permutation and pushed the final
  indexed table. The first 101,042 representatives have
  completed, and the remaining ranges are underway. A least
  anchor test reduces the 5,575- and 3,978-strip controls to
  393 and 264 completions to test. The optional prefix
  canonicalization covers the same classes on the last 50
  weight-57 profiles. The width-eleven depth-five run
  exhausted two children of task 64 with no packing.

- 2026-12-29. The degree-10--12 family with at least nine
  degree-twelve vertices in total must have a degree-12 edge.
  Added the excess-six branch to both load-119 core packers.
  A deleting-column bound gives minimum column size seven
  for the load-103 cores. The near-regular middle range now
  uses the least-anchor branch after index 157874.

- 2026-12-29. Resumed from GitHub at `1aa79d8`. The
  complete primary load-103 tasks [0,148) yielded 3,030
  cores. The exact completion checker also rejected the
  1,001 cores emitted by unfinished task 148 and all 1,142
  cores from the interrupted independent enumeration.
  Recorded the two general load-119 exclusions at maximum
  row sizes 10–12 and restarted the near-regular tail.

- 2026-12-29. Lean checked the benchmark certificate and the
  tight-vertex counting step. The restarted weight-56 searches
  completed 46,518 corner representatives and both completion
  programs rejected all 81,224 retained strips. This leaves
  [219240,231855) in the primary coverage. The canonical
  load-103 restart found another 748 checked cores in task 148.
  Saved the depth-five split for that task and 49 completed
  load-110 maximum-eight tasks.

## 29 December 2026 CST · Mac continuation

Pulled 8afdbf3. The representative SHA-256 matched. Ran 25 disjoint
least-anchor shards of at most 512 from 219240 to 231855 on nine CPUs.
The driver compared the two strip sets, then both completion logs
were checked for complete consecutive indices and all-zero flags
(111023 retained). Previous receipt union exactly [0,219240).
Earlier column-only strip replays still needed. make z18 passed.

## 29 December 2026 CST · Mac width-ten acceleration

Depth-five raw tasks 2242..2264 all complete, 1648639 leaves,
1894 packed cores, all rejected by z18_complete_ten (3000000 nodes
per core). Continue depth four with canonical prefixes starting 149.
Only rows in experiments/z18/load103-mac.tsv are claimed here.

Apple Clang native C++20, one thread, load 103 max seven, minimum
column seven. On task 2242 the original used 15.91 user s, counting
triples in two words took 15.39, also caching pair masks took 11.92.
On [2243,2245) original 19.16, pair cache plus triples 13.88, adding
forced-prefix aggregation 9.40 s. All packed masks byte-identical on
the respective comparisons. Timing under concurrent load. Width ten
stores 120 triple counts as three threshold bitsets. If all remaining
rows are needed, detect a fourth occurrence by combining precomputed
prefix counts with those already selected (4+0, 3+1, 2+2, 1+3).
The deferred raw-row method remains selectable via -DROW_INTERSECTIONS.
make z18-anchor-check and 20 regression tests passed with GNU 16.

## 29 December 2026 CST · Strip replay

Earlier ranges with column-only coverage formed exactly [101042,154290).
Replayed in 104 least-anchor shards. Every raw count matched the prior
receipt, both implementations produced identical strip sets, and both
finishers reported zero witnesses at all retained indices. Raw 20808,
retained 2098. Union of non-column-only receipts now covers [0,231855).
Depth-five load-110 work started in the six listed ranges, except the
already completed children 141 and 142. See NEXT_STEPS.md.

29 December CST. First 395 load-103 tasks checked on Mac reject 13036
cores. Started load-110 depth-five receipts for the remaining heavy tasks.

29 December CST. Apple M3 Pro Metal solver now accepts row/column
profiles separately and checks all chains including best degrees.
Seed 15003 197_d/197_e 16384 524288 32768 512 best 21 in 463.275 s.
On 15004 8192 32768 8192 480 the smallest-index loss loop gave
byte-identical best 23 but took 15.946 vs 14.676 GPU seconds.
Kept original loss kernel. Seed 15005 197_a/197_d 16384 524288
65536 448 started. Depth-four load-110 canonical tasks 136..228
started in runs/z18/mac110d4. These are separate from depth five.

29 December CST. Full completion now generates legal supports directly
by highest bit and stores old triple thresholds, preserving ascending
mask order within degrees. Original and new output agree bytewise on
all 3442 cores in load-103 task 527, including search node counts.
CPU 18.94 to 15.98 seconds on that range (wall 21.824 to 18.883).
Width 11 and 12 builds compiled. Their runtime equivalence is untested.

29 December CST. Load 103 through 398 completed tasks with 26437 cores rejected.

29 December CST. Width eleven triple masks matched tasks 139 and 140 in 57.02 vs 65.59 CPU seconds.

29 December CST. 54 depth-five load-110 tasks finished without packing survivors.

29 December CST. First 12000 outputs each of load-103 tasks 653/655
rejected by macComplete at 3000000 nodes per core. Prefix receipts
only. Metal seed 15005 finished 8589934592 updates best 16 in 500.38 s
with final recount. GPU4 continuation 15006, 32768 x 524288,
period 32768 spread 128 mode 1 initialized from 15005.

29 December CST wrap-up. Stopped all campaign jobs on request. The
55 completed load-110 depth-five tasks have no packs. The two remaining
load-103 tasks and active load-110 tasks were interrupted. Saved the
15006 intermediate board, weight 197, twelve K44 by direct recount.
See NEXT_STEPS.md for the exact split and pivot recommendation.

2026-12-29 20:07 UTC. Paused load-110 m7p5_d6 (Solver A) cleanly on user request.
Seven additional tasks finished with 0 packing survivors (+61,776,293 leaves):
4206 (6,303,562), 4207 (11,658,113), 4209 (2,820,901), 4290 (10,960,830),
4291 (12,807,888), 4292 (7,503,173), and 4295 (9,721,826). Cumulative
m7p5_d6 progress is 1,165/1,730 canonical tasks (368,796,962 leaves, 0
survivors), leaving 565 tasks in experiments/z18/load110-m7p5-d6-todo.ids.
Task 4289 was in flight when stopped and remains in todo.ids. Measured
throughput on the 4-vCPU Xeon (after killing orphaned Dec 27 bench_bit.lean
PID 39128) is ~6,300 leaves/s/core (~25,000 leaves/s total). Confirmed
verifiers/z18_degree197.py yields basic_pairs=0 with CAP[10]=102 and
CAP[11]=109. Added multithreaded, task-split independent Verifier B at
verifiers/z18_anchor_B_mt.cpp (compiled cleanly with -Wall -Wextra, not
yet run).

2026-12-29 / 2026-12-30 UTC. **CLOSED & DOUBLY VERIFIED: z(18,18;4,4) = 196.**
Completed the full Mac M3 Pro (11 CPU cores + 14-core Metal GPU) campaign:
- Hybrid Metal GPU Solver A (`solvers/z18_gpu_m7p5.mm` + `solvers/z18_gpu_pack.metal`,
  219,583 leaves/s sustained, peaking at 321k leaves/s) closed all 1,730/1,730
  canonical depth-6 tasks of load-110 max-row-7 pair<=5: 1,573,635,266 leaves,
  1,568,612,854 supports, 56 packing survivors (all 56/56 proved `empty` by
  `complete11` in `experiments/z18/load110-m7p5-d6-survivors-result.tsv`;
  commit `d6376c2`).
- Independent Verifier B (`verifiers/z18_anchor_B_mt.cpp` and hybrid Metal
  `verifiers/z18_gpu_B.mm`, preserving `fours[]`/`used[]`/`covers[]`,
  reverse-order `choose()`, and direct `compatible()` replay) double-verified
  every subcase:
  - Load 103 max-row-7 (`P(10) <= 102`): 54,913,847 leaves, 53,611,621 supports,
    41,999/41,999 `complete10` `empty` (`experiments/z18/load103-verB-complete.txt`,
    commit `ed34b85`).
  - Load 110 max-row-7 pair>=6 (`minCol=8`): 2,193,196 raw uncanonicalized leaves,
    0 packed (`experiments/z18/load110-m7-pair6-verB.txt`, commit `02e75ec`).
  - Load 110 max-row-8 (`minCol=8`): 407,611,446 leaves, 406,288,845 supports,
    sole survivor `4222` exact match with Solver A, proved `empty` by `complete11`
    and independent Python (`experiments/z18/load110-max8-verB-complete.txt`,
    commit `318696f`).
  - Load 110 max-row-7 pair<=5 (`minCol=8`): 1,730/1,730 tasks, 1,573,635,266
    leaves, 1,568,612,854 supports, 56 exact-match survivors, 56/56 `empty` —
    100% exact bit-for-bit parity with Solver A (`experiments/z18/load110-m7p5-verB-complete.txt`,
    commit `630c02e`).
- Degree-profile closure: `verifiers/z18_degree197.py` with `CAP[10]=102, CAP[11]=109`
  outputs `initial_profiles 740`, `local_profile_pairs 0`, `side_slack_pairs 0`,
  `flow_profile_pairs 0`.
- Added self-contained LaTeX proof `paper/z18/z18-eq196.pdf`, Lean reduction
  `lean/z18/Z18Eq196.lean` (uncompiled locally), organized `paper/` and `lean/`
  into `cyclic/` and `z18/` subfolders, and cleaned up superseded partial files
  (commits `b2156eb`, `3e5bb67`, `5abdf89`).
- Next campaign started: asymmetric Book Ramsey number `R(B_5, B_20)`.
  - Verified exact global bounds on *Leaps in Bounds*: **`46 <= R(B_5, B_20) <= 50`** (`book-ramsey-5-20-lower-46`, Dec 15, 2026; `book-ramsey-5-20-upper-50`, Dec 25, 2026, Lean 4). Any $(B_5, B_{20})$-free witness on $N \ge 46$ vertices is a new lower bound.
  - Exhaustive symmetric Cayley sweeps (`solvers/b5_20_cayley49.cpp`, `b5_20_cayley48.cpp`, `b5_20_n46_hunt.cpp`): **0 witnesses** across all symmetric Cayley graphs on $\mathbb{Z}_{46}$ ($2^{23}$, `0.07s`, best `138`), $\mathbb{Z}_{47}$ ($2^{23}$, `0.06s`, best `188`), $\mathbb{Z}_{48}$ ($2^{24}$, `0.24s`), $\mathbb{Z}_{49}$ and $\mathbb{Z}_7 \times \mathbb{Z}_7$ (`23,401,350`, `0.35s`).
  - Multi-block / abelian / dihedral CPU Tabu & SA solvers (`b5_20_block_tabu.cpp`, `b5_20_abelian_blocks.cpp`, `b5_20_n46_hunt.cpp`) and Metal GPU SIMDgroup SA solvers (`b5_20_gpu.metal` v1 ~200M flips/s; `b5_20_gpu_v2.metal` v2 with hinge moves + degree-preserving 2-switches + 32-band temperature ladder ~85M moves/s):
    - **`N=45` (`3×C15`)**: **`cost=0 PASS`** (`experiments/b5_20/n45_3c15_pass.txt`, `deg=[15,16]`, `redCN∈{2,3,4}`, `blueCN∈{16..19}`), independently matching `R(B_5, B_20) >= 46`.
    - **`N=46` (`3×C15+1`)**: **`cost=15`** (`experiments/b5_20/n46_3c15_cost15.txt`, `deg=[15,17]`, `maxRedCN=5 (bad=15)`, `maxBlueCN=19 (bad=0)` — only 15 bad red edges by 1, 0 bad blue pairs!).
    - **`N=48` (`3×(Z_2×Z_8)`)**: **`cost=120`** (`experiments/b5_20/n48_3z2x8_cost120.txt`, `deg=[18,18]`, `badRed=88`, `badBlue=8`).
    - **`N=49` (`3×(Z_4×Z_4)+1`)**: **`cost=224`** (`experiments/b5_20/n49_3z4x4p1_cost224.txt`, `deg=[16,19]`, `badRed=144`, `badBlue=32`).
  - Paused at user request and pushed all solvers, snapshots, and handoff notes to `origin work`.

30 December 2026 CST · Subset-cap audit. Both final widths permit
outside columns containing the anchor. The updated paper derives
a 36 versus 26 contradiction without profile enumeration. Lean 4.24.0
checks the matrix reduction conditional on SelectedCaps (2.46 s).
A new Lean packing relaxation rejected all 57 stored width-eleven
cores at 76 ones in seven slots. One-step lookahead alone left eight
unresolved. Recursing at average ten closed all eight. Native build
and replay took 6.82 s. Input coverage remains external.

Width-ten pilot. Caching masks of size ≥ 10 reduced CPU time for the
same 200 relabelled cores from 8.15 to 5.86 seconds (Apple arm64).
A conservative cutoff at average < 10 left one unresolved case among
the first pilot's 2,088 images. Restoring all eligible masks whenever
the average falls to nine or less rejected that case too. The width-11
batch passed again using the parallel checker. Timings are local.

30 December evening CST. Lean-only path. Fresh rebuild with Lean 4.24.0
confirmed Width9, Bridge, and the bitset search soundness in Fast10Sound
against the exact implementation from 9b68276, named Certified10.
Linking that module without Pack caused a loader crash. Both are now
linked together by the Lean compiler. ExtendSound validates a generic
prefix cut. ElevenSound proves the width-eleven bound from tests at
first sizes 7 through 11 and the ten-neighbour bound, using selected
columns of sum ≥8. Run10 and Run11 both passed. CanonSound proves
the prefix permutation test by producing an improving row and column
ordering under any rejection. Its pruning is optional in ElevenSound.
The older saved survivor lists are unnecessary on this path.

Native first-row-9 canonical run passed after 127 s elapsed (94 CPU
seconds). Stopped its unpruned counterpart after more than five minutes
without a result. The same symmetry test at depths 6 and 7 reduced
width-ten load-103 shard 14 from about 51 s to 21 s under changing CPU
load. Started a fresh set of shards using the optimized definition.
ProjectedSound proves that initial support generation can ignore column
eleven, then filter against the full eleven. Applied only at first rows
7 and 8. No timings for those two cases yet.

Clean Lean-only base replay (arm64 Lean 4.24.0) checked all dependencies
through Reduction in 166.7 s elapsed under concurrent load. This includes
the width-9 proof and width-11 maximum row 9–11. Width-10 pilot workers
passed 32/40 before switching builds, with uneven runtimes. The 128-way
width-11 pilot passed Part8_0. No pilot binary counts toward the final
result. The full replay now schedules both groups in one queue to
prevent idle cores while a slow width-10 worker finishes. Checkpoints
are reusable only on matching sources and compiler.

## 2026-12-31 — Pure Lean 4.24.0 proof of $z(18,18;4,4) = 196$ complete (`Exact.olean`)

- **Formalized & proved sound two major pure-Lean optimizations (zero `sorry`s)**:
  1. `lean/z18/Projected.lean` + `lean/z18/ProjectedSound.lean`: hitting-set unanchored support generator (`collectHit`) + split active-pair excess checker (`filterActiveSplit`, `okSplit`, `noExcessFast`), proved sound in `leaf11_sound`.
  2. `lean/z18/Pool.lean` + `lean/z18/PoolSound.lean`: `UInt64`-bitmask `SmallPool` DFS (`dfsSmall`, `nib11` nibble column-count tracker, `applyColMasks`, `buildCompatOld`, `filterByNew`) for `rem ≤ 8, ties == 0, minRow ≥ 4, cands ≤ 64`, proved sound in `dfsSmall_sound` / `visitSound` / `shards_sound`.
- **Condensed `lean/z18/`**: Removed legacy distributed-cloud scripts and duplicate drafts (`worker.sh`, `finalize.sh`, `parts.sh`, `Fast10.lean`, `Pool9.lean`, `Run9.lean`, `experiments/z18/pure-shards/`).
- **Full pure-Lean verification (`bash lean/z18/verify.sh`)**:
  - Built all shared soundness proofs and `libPool.so` / `libCertified10.so` purely from Lean-emitted C (`lean -c` + `leanc -O3`).
  - Verified **40/40** Width-10 shards (`Width10.olean`, ~14 min on 10 cores) and **256/256** Width-11 shards (`Part7_0..127`, `Part8_0..127` → `Verified.olean`, ~6.5 h active wall time on 10 M3 Pro cores).
  - Built `build/pure/Exact.olean` cleanly; added `Z18Eq196.upper_18_4_196` directly over `Fin 18 → Fin 18 → Bool` matching `LeapsInBounds.Zarankiewicz.UpperBound 18 4 196`.
  - `#print axioms Z18Eq196.exact196` and `#print axioms Z18Eq196.upper_18_4_196`: `[propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]` (zero `sorryAx`, zero custom axioms, zero external C++/Metal/Python trust).
- **LaTeX PDF & Leaps in Bounds submission**: Updated `paper/z18/z18-eq196.tex`, rebuilt `paper/z18/z18-eq196.pdf`, and prepared the attested Lean certificate package in `submissions/leaps-in-bounds/` for `zarankiewicz-18-4` (`204 → 196`).

## 2027-01-01 UTC · Leaps in Bounds kernel replay

Checked the [certificate rules](https://github.com/daniel-munro/leaps-in-bounds/blob/8d44f667e7128c6129b53d4ce1a2cc069ecd752e/certificates/README.md)
and the matching upper bound from [Collins et al.](https://arxiv.org/abs/1604.01257).
The z(9;4) ≤ 61 proof compiled in 1.2 s, with local type and axiom audit
and leanchecker replay in 13.6 s including compilation on M3 Pro. No search
or generated witnesses. Existing lower evidence is verified upstream.
The z(18;4) ≤ 202 draft repaired 15 Lean diagnostics and checked its final
conditional reduction in 6.5 s together with the canonicalization lemmas.
The two rectangular premises remain open in this kernel-only development.

Generalized the packing proof to n = 2t+1 for t = 4,5. The combined
`bash lean/leaps/checkOdd.sh` run passed both type and axiom checks and
kernel replay in 8.624 seconds. Upstream 8d44f66 lists lower certificates
for both values. A search of open PRs by the two constant IDs found no match.

The three z18 auxiliary top checks and 152 shard equations compiled together
in 337.11 seconds. This tests the Boolean outputs only. No implication from
those outputs to the rectangular bounds has yet been established.

## 2027-01-01 UTC · Exact 196 submission audit

Upstream 1bf4f60 still lists the verified 196 lower witness and 204 upper
certificate. In 37.85 s the local audit regenerated 297 files, matched
the stored sources, recompiled the final 4.24 aggregations and checked
the statement shared with 4.36. Lean kernel replay on 4.36 passed for
the equivalence and the unconditional lower bound. The upper computation
was reused, not repeated. No public submission or visibility change.

## 2027-01-01 UTC · Sizing a kernel-only proof of z(18;4) <= 196

Goal: replace `native_decide` by kernel reduction. No kernel proof of 196
was obtained. Sources are in `experiments/z18/kernel-sizing/`. Counts marked
"est." are sequential importance sampling estimates with fixed seeds, not
certificates. Local-search maxima are lower bounds only.

- Weight 197 forces a degree-11 line of load 121 unless a tight line of
  another degree occurs, so 17x11 K(3,4)-free cores of weight 110 must be
  excluded. Row pattern 7^8 6^9 alone has est. 2.5e8 classes (`est.cpp`).
  At the measured 3-5 us per kernel step, a check of only 36 steps per core
  is already about 10 hours, against a 350 minute job limit.
- Eight size-7 rows on 11 points have 8,176 classes by invariant hash
  (`sev.cpp`; not yet certified) with 58 compatible size-6 rows on average.
  This start is much smaller than the 10x10 corner start.
- Rejected: completing 56-corners on both sides (almost all extend),
  branching on large outside columns first (est. 5.6e9 supports), degree
  bookkeeping as an LP (tight lines with five irregular neighbours remain),
  and contradictions from few rows (40 of 43 sampled 13-row prefixes still
  reach the required outside weight).
- Rejected: averaging a cap on the joint load of two parallel lines. Local
  search suggested a cap, but the 196 matrix violates it: two degree-11
  lines sharing six columns have core sum 220 (`wit.py`). Counts of extremal
  pairs found by that search are therefore not reliable.
- Smaller targets: 198 needs cores 11@111 (est. 1.8e5 classes) and 10@104
  (est. 3e3 classes) at weight 199. In 400 sampled 111-cores no four outside
  columns reach the required 44 (`pk.cpp`). 199 needs 11@112 (est. 60
  classes), 10@105 and 12@121. Neither bound has been proved in the kernel.

### Follow-up: packed kernel arithmetic for 196

Target raised to about 4.5 h of kernel work (350 minute verification job).
Bitwise operations on 1-8 Mbit literals run at roughly 3-4 GB/s in the Lean
kernel (`throughput.lean`, single runs), so 4.5 h allows about 4e14 bit
operations, or about 8e5 per core for an assumed 5e8 cores in total.
In 338 importance-resampled 7^8 6^9 cores (`uni.cpp`, `pk.cpp`) no four
outside columns reach the required 44, and 212 already fail at three
columns. Reaching that point costs about 317 compatible pairs per core.
A hand count of the packed check gives roughly 5e6-1e7 bit operations per
core, so this design is about 10 times over budget before overhead. It was
not implemented. The hand count is an estimate, not a measurement.

### Follow-up: zero-sum scores reduce the 196 case count

New reduction. For a line i and arbitrary functions q, t, A, score its core by
row overlaps minus column overlaps divided by their size, the same for triples,
and an antisymmetric degree term. Each pair or triple is seen from both sides
with opposite sign, so the scores sum to zero over the 36 lines. Hence some
line has score >= 0, and only such cores need exclusion. `identity.py` checks
the identity exactly with random scores on the 196 matrix and three random
matrices. A general proof is not yet written in Lean.

Scores were fitted by adding cores found by multilevel splitting
(`split.cpp`, `fit_loop.py`, seeds fixed, `fit_log.txt`). After four rounds the
estimated number of classes with score >= 0 over degrees 8-14 is about 2e7,
against at least 5e8 before: 11@110 1e7, 10@102 5e6, 11@109 2e6, 12@118 2e6,
10@103 7e5, others smaller. Intermediate fits failed badly on light cores
(up to 1e21), so tails must always be checked. Only a third of the lighter
weights are revisited per round, and degrees below 8 or above 14 are untested.
Adding four-line, rectangle and 3x3 terms gave only 1.7e7. These are sampling
estimates, not proofs.

Open: cheap enumeration. Pruning by score acts mainly on nearly complete
cores. Corners times completions still suggests about 1e9 search nodes.

### Follow-up: a linear program excludes every sampled core (1 January 2027)

For a fixed core, let n_y count the outside columns equal to the row set y.
Each four-row set q with m(q) core columns gives sum of n_y over y containing q
at most 3-m(q). Maximising total size over 18-k columns bounds the outside.
HiGHS, floating point, 18 cores per type unless noted (`config_lp.py`):

| core | needed | median bound | largest bound |
|---|---|---|---|
| 11@110 | 76 | 72.64 | 74.40 |
| 11@109 | 77 | 73.26 | 76.05 |
| 11@108 | 78 | 75.87 | 76.73 |
| 11@106 (17) | 80 | 76.74 | 78.28 |
| 10@102 | 85 | 82.04 | 83.28 |
| 10@100 | 87 | 84.52 | 86.49 |
| 10@97 (12) | 90 | 86.34 | 87.65 |
| 12@118 | 67 | 63.59 | 65.40 |
| 12@116 | 69 | 65.72 | 66.69 |
| 12@113 | 72 | 67.18 | 69.50 |

All were excluded, as were 18 of 18 cores with score >= 0 at 11@110, the
hardest kind (bound at most 75.92). Minimising total weight gave dual
certificates on 6 to 50 four-row sets (9 cores, `lp_dual.py`). Small samples.

Failures recorded the same day:

- Symmetrising the unknown rows: with 8 to 12 known rows the bound is 81 to 89
  where 76 is needed (`slp.py`).
- Random column subsets of the 196 matrix: 11 columns give 196 to 197, 8 give
  197.7 to 200.5, 6 give 202 to 204, 4 give 206 to 208 (`jlp.py`).
- Weights depending only on m(q), or also on row sizes or overlaps: 77 to 86
  (`canon.py`).
- Dense square subgrids forced by weight 197: 10^9.4 to 10^15 classes
  (`cnt.cpp`). Column-first listing peaks at 10^8 to 10^11 (`colk.cpp`).
- Scores per degree profile: 10^7.1 to 10^7.4 survivors for the irregular
  profiles, so no gain over one global score. Adding the best single outside
  column: 10^7.36 against 10^7.30.
- Row-first listing with score pruning: 205 of the 8,176 classes, still about
  9e9 partial sets in total. Pruning acts only on the last row (`tb.cpp`).

Survivors of the score filter have rich outsides (about 212 columns of size 11
and 1,220 compatible pairs each), so excluding them by pair search is costly.

Kernel timing of a synthetic mask loop (Lean 4.36, `decide +kernel`, one run
each, whole process, `mask_loop.lean`): per step five ANDs, one XOR pair and a
zero test. 26,700 steps at 64 bits took 0.75 s, 26,700 at 50,000 bits took
1.42 s (1.8 GB peak), 8,000 at 300,000 bits took 1.08 s (3.0 GB peak). Memory is
kept until a declaration ends, so the search must be split into many theorems.
This times the loop only. It is not an engine and proves nothing about 196.

Shared certificates (failure). For class 4000 of `sev8.txt` (70 candidates,
8,736 cores) optimal weight functions of 8 random cores were applied to all
cores, with up to 3 rounds of relabelling the nine 6-rows. Each excluded 0.03%
to 0.10% of them, 0.45% together (`lam.py`, `share.cpp 4000 1 lam.txt 3`).
Weights fitted to groups of cores sharing at least 7, 6 or 5 of the nine rows
excluded 4-12 of 42-140, 0-4 of 202-250 and 0 of 250 (`robust.py`, three centres
each). One class only. At this rate 3.6e8 cores need tens of millions of
certificates, so the linear program does not give a route within the limit.

198 sizing: with 205 of the 8,176 classes, adding a ninth 7-row (3.5 choices)
and eight 6-rows visits about 7,800 partial sets and ends in 62 cores
(`t111.cpp`). Dividing by nine for the choice of eight rows gives about 2e5
cores, matching the earlier estimate of 1.8e5, and 2.5e7 partial sets.

Row caps in the symmetrised linear program (failure). Assume every row has
degree at most 11, so a known row with t core marks lies in at most 11-t
outside columns. With 9, 10, 11 and 12 known rows the bound was exactly 77 on
all 9 sampled 11@110 cores, where under 76 is needed (`slr.py`). 77 is just the
sum of the row caps, so the four-row constraints add nothing at that stage.

Proved the exclusion rule in Lean 4.36.0 (`lean/leaps/outside/Cover.lean`,
`outside_lt`; axioms propext, Classical.choice, Quot.sound). It turns a valid
weighted certificate into a strict bound on outside weight. It is a general
lemma. No core has been excluded with it in the kernel yet.

Unweighted certificates. For a core, Z is the set of four-row sets in three
core columns and F a few sets in two. If no s rows meet every set in Z and F,
the m outside columns weigh at most m(16-s)+|F|. Greedy search with restarts
(`hit.cpp`) certified 120 of 120 cores 11@111 at weight 199 (at most 6 extra
sets for s=6), 149 of 150 cores 10@104 at 199, 65 of 150 cores 11@110 at 197,
85 of 150 cores 10@103 at 197, and 261 of 1,318 score survivors at 11@110.
Uncertified means the greedy search failed, not that no certificate exists.
Weighted certificates covered 18 of 18 in both 11@111 and 11@110 (`nodes.py`),
but checking them by branching takes 1,100 to 2,700 steps each.

Lean: `Hit.lean` proves the mask check sound (`unhit_sound`, `outside_le`).
The kernel accepted 100 certificates found this way in one declaration, 3.5 s
wall time with elaboration and 1.6 GB peak. This excludes sample cores
only once the link from K44-free matrices is proved.

Link and speed. `Link.lean` proves `exclude`: for a core given by its rows, the
4 by 4 condition and a valid certificate bound the outside weight. `Bench.lean`
applies it to 100 sampled cores 11@111 with total weight 199: all are excluded
in the kernel with the three standard axioms, `type checking took 1.5s` (one
run). Matching on certificate fields keeps row numbers literal, so the kernel
reuses row masks, which cut the hitting check from about 30 to 2.5 ms.
These are samples. Nothing yet proves that the list of cores is complete.

## 1 January 2027 · z(18;4) ≤ 200 in the Lean kernel

`Karp.upper200` is proved with the three standard axioms. The local Leaps checker
(`check_lean.lean`) returned no errors: 112 s, 5.0 GB, one run.

Three causes of slowness were found by timing. `Nat.log2` is not accelerated in the
kernel, so bits are now found with a table of discrete logarithms. Checking symmetry
witnesses row by row took over 50 s, and exchanging columns in all rows at once takes
12.8 s. Large numbers with equal low 64 bits collided in the kernel cache, and a salt
cut a complete core from about 75 to 10 ms.

Sizing 199: 4.6e7 steps and 638,700 cores, about 4.5 h at the current speed. Applying
the outside rule to partial cores removes most complete cores but few steps.

An outside suggestion (pasted by the user) took 110 and 103 as the values of
z(17,11;3,4) and z(17,10;3,4). Explicit cores of weight 112 and 104 refute both, so its
slack of 13 at (11^17, 10) is at least 48, and degree counting leaves thousands of
sequences (22,660 with our caps and a rough cap above width 12).

Submitted z(18;4) ≤ 200 to Leaps in Bounds as pull request 1294, at the user's request.
Before that the width-10 search was split into three theorems and the width-11 parts
were chained, so that parallel builds need less memory. Their own check passed locally
in 303 s with 5.6 GB.

## 2 January 2027 · attested 196 merged, kernel proof of 198 stopped unfinished

The attested z(18;4) ≤ 196 was merged on Leaps in Bounds (pull request 1309). Their rules refuse a new certificate weaker
than the strongest existing one, attested or not, so a verified 198 can no longer be added. Found only after most of the
work on 198 was done. The user then stopped it.

What was learned on the way to 198:

- 3,543 of 642,470 width-11 cores fail the plain picks. On 24 of them, comparing after 3 picks takes about 0.1 s, after
  2 picks 0.3 s, after none 1 s. Restarting the picks from each row costs 70 ms and settled 1 of 24.
- Six cores fail every plan with the simple weight, although their exact outside excess is 3 (room 6). Counting the rows
  that can join together with the highest new row (`ext2`) settles all six in the kernel, 5 to 17 s each. 60 random hard
  cores pass: median 0.14 s, mean 0.37 s, maximum 8.2 s.
- Lean 4.37.1: `subs_card` by evaluation took 30 s of type checking and was replaced by an induction taken from the z17
  work. Building the tree for 11@111 takes 115 s. The cause of the slowdown was not investigated.
- The first package build failed after 157 s while the script reported success (no `pipefail`). Fixed.
- Passed in the package build: caps, RunsB0, RunsA0 to RunsA2 (58, 130, 143 s CPU; 63, 307, 1148 s wall under load).
  RunsA3 to RunsA23, Main198 and the replay were not run.
