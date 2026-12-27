# Resuming the campaign

Start with `git status -sb`, `make test` and [RESULTS.md](RESULTS.md).
The files in `runs/` and `.cache/` are optional. The user authorized pushes
to `origin work`. Do not post to any other service.

## Priority 1 · Decide order 207

Run `make verify16` to check all orders through 206 and the separate
certificate at 208. A single sixteen-colour partition at 207 would
establish $M(16)=209$ using the verified size bound at 209. Ruling out
every such partition would instead give $M(16)=207$.

The 14-mark exclusion forces fifteen classes of size 13 and one of
size 12. The [batched search](docs/cyclic16.md#reusing-the-first-two-pairs)
has recorded 4,075,000 trials at batch size 512 without a solution.
Batches can overlap. The [summaries](experiments/reflect207.jsonl)
include the seed ranges and flags. New ordinary, dense and short-centre
workers can use disjoint ranges starting at 4007, 4105 and 4204
respectively (or 5004, 5102 and 5202 in the 5000–5299 AVX2 queue).
Reserve 3000–3299 and 5000–5299 for active campaigns.

On the two-CPU host 4006 finished without a cover. Next run
4204 as below, then 4007 removing `--short-centre` and 4105
replacing it with `--dense`. Both local queues completed. No local jobs are active.
The [punctured certificate](records/punctured207.tsv) covers every
site except zero with sixteen colours, with G marking the hole. Run
`python3 -m unittest tests.test_certificates.Checks.test_punctured207`
after `make build/differences`. The prototype succeeded at seed 1,
trial 190. See the [replay commands](docs/cyclic16.md#deleting-one-site-at-207).
The [local repair check](docs/cyclic16.md#how-many-full-classes-must-change)
is complete. Run `make crosscheckrepair207`. Every solution must
replace at least seven full classes of this word.
The packed incidence filter passed all controls in four builds.
Run `build/reflect207 1811 4096 512 --rare <build/207.txt` to check
190,566,339 branches and 1,247,388 union hits.

The [mixed-involution check](docs/cyclic16.md#mixing-two-affine-involutions-at-207)
now matches for all 2,384 regions of size 52 and 17 of size 51.
Run `make crosscheckmixed207 crosscheckshort207`. One or two
minority pairs reduce to a single involution for existence. The
alignment argument works for any region size. The three-pair
program found 0, 10 and 50 supports for 116, 91 and 206, respectively.
The independent CRT check matched all three tables, including 206.
There are 57 distinct 78-site supports. The first five-pair search
found no completion in any of the 171 support/multiplier cases.

```bash
make library207 build/threepairs207 build/checkthreepairs207
build/threepairs207 --test
(
  ulimit -t 300 -v 2000000 -f 8192
  for u in 116 91 206; do
    build/threepairs207 "$u" <build/207.txt >"build/three-$u.txt" || exit 1
    cmp "build/three-$u.txt" "experiments/three-$u.txt" || exit 1
    build/checkthreepairs207 "$u" "experiments/three-$u.txt" <build/207.txt || exit 1
  done
)
```

Use a higher cap on slow machines for the CRT check. The first
77-site runs gave 0, 5 and 41 supports for 116, 91 and 206, or
42 distinct regions. Reproduce the completed calculations below.

```bash
make build/fivepairs207 build/threepairs207 library207
(
  ulimit -t 300 -v 2000000 -f 8192
  build/fivepairs207 experiments/three-{91,116,206}.txt <build/207.txt >build/five.tsv
  for u in 116 91 206; do
    build/threepairs207 "$u" --short <build/207.txt >"build/short-$u.txt" || exit 1
    cmp "build/short-$u.txt" "experiments/short-$u.txt" || exit 1
  done
)
```

Next run the 77-site complements with
`build/fivepairs207 experiments/short-{91,116,206}.txt <build/207.txt >build/five-short.tsv`
under the same caps. Extend the independent CRT program to normalize
the short pair. Check both sets of complements by a second algorithm
before claiming any three-pair exclusion. Then consider a four-four
split if feasible.
Repeat only unlogged reflection seeds.
The seven-image result and the full 13-mark library were reproduced
on this host.

An entire partition must have [trivial affine stabilizer](docs/cyclic16.md#a-necessary-asymmetry-at-207).
Run `make build/invariant207 && build/invariant207`, then
`python3 experiments/affine207.py < build/207.txt` to cross-check.
The [partial order-11 check](docs/cyclic16.md#partial-orbits-of-eleven-full-rows)
excludes seven or more images. To replay after regenerating the library,
run `build/partial11 3 < build/207.txt > build/partial11.tsv` and
`python3 verifiers/partial11.py build/partial11.tsv < build/207.txt`.
The [alternative central pair](docs/cyclic16.md#putting-zero-in-the-short-class)
has 74 choices, independently checked. Run
`python3 experiments/centres207.py <build/207.txt` to verify.
Append `--short-centre` after 512 in the Bash block below for that mode.

The [pair-union classification](docs/cyclic16.md#which-involutions-can-preserve-eight-pair-unions)
is complete. Only reflection survives. Run `make build/checkpaired207`,
`build/paired207 <build/207.txt`, and `build/checkpaired207 <build/207.txt`
to reproduce it. The programs use different normalizations (300 and
78 tails).

The [order-three exclusion](docs/cyclic16.md#four-disjoint-triples-of-full-classes)
is complete. Run `make build/checktriples207`, then
`build/triples207 <build/207.txt` and `build/checktriples207 <build/207.txt`.
Both found 834 normalized multiplier triples, and 144 placements in
17 translation cosets with no valid complement.
Two reflection centres reduce to one by
[translation](docs/cyclic16.md#allowing-two-reflection-centres).

All four seven-image anchors are complete. Run `make crosscheckseven207`
to check the 120 four-omission cases independently. See the
[replay instructions](docs/cyclic16.md#partial-orbits-of-eleven-full-rows)
for the primary enumeration.

### Restart from a clean checkout

Run these commands from the repository root on branch `work`. If
`build/207.txt` already has the hash below, skip the library generation.

```sh
git pull --ff-only origin work
make test verify16 library207
sha256sum build/207.txt
```

The [saved library](experiments/library207.txt) contains 493 rows.
`make library207` checks all unordered sums and restores the byte
format used by the original enumerator, preserving an existing file.
To regenerate from scratch run
`build/modular 207 13 0 >build/207.regenerated` then
`cmp build/207.regenerated build/207.txt` (233 CPU seconds on the EPYC). Its SHA-256 digest is
`82b30f76bb702b2345c75359fe4b7d66487eb06b6fa2b618673230ae0af6eddb`.

Check the CPU and memory quotas first. Run the following Bash block
once per worker, choosing a fresh seed each time. With four CPUs,
use up to four concurrent workers, including any Lean size checks.

```bash
(
  set -eC
  ulimit -t 1800 -v 3000000 -f 8192
  seed=4204
  mkdir -p runs/207
  out="runs/207/$seed"
  build/reflect207 "$seed" 50000 512 --rare --short-centre < build/207.txt > "$out.tsv" 2> "$out.json"
  cat "$out.json"
  if test -s "$out.tsv"; then
    python3 -O verifiers/sums.py "$out.tsv"
    build/differences < "$out.tsv"
  fi
)
```

Only count trials from completed summaries. Keep raw output under
`runs/`. On success, stop the other queues, check the order and colour
count, and save the verified word in `records/cyclic16.tsv`. Record the
seed and replay instructions. Update the coverage tests, `make verify16`
and the Lean theorems to cover all orders through 208. Commit and push
each verified milestone to `origin work`.

### Independent checks

- The [independent 13-mark enumeration](docs/obstruction.md#completeness-of-the-13-mark-library-at-207)
  matched the saved 493 bases. Replay it with `make crosschecklibrary207`.
- Both [14-mark circular-distance exclusions](docs/obstruction.md#fourteen-marks-at-207-and-209)
  (`make crosscheck209` and `make crosscheck207`) are complete and logged in
  [experiments/distances209.jsonl](experiments/distances209.jsonl) and
  [experiments/distances207.jsonl](experiments/distances207.jsonl).
- Run `make lean181` for the complete proof of $M(15)=181$ and
  `make lean209` for the two remaining possibilities for $M(16)$.

## Verification and other directions

- Run `make verify15` and `make crosscheck181` for the two upper-bound
  searches. The [draft](paper/cyclic15.pdf) gives the proof.
- Run `make lean` with Lean 4.24.0. See the [Lean notes](lean/README.md)
  for the exact theorem statements and assumptions.
- To repeat selected constructions, use
  `python3 experiments/replay.py 155 181 203` after `make`.
- Other targets include $H(9,12)$ at lengths 109–114 and the interval
  problem $SR(12)$. Read [the source comparisons](RESEARCH.md) before
  selecting parameters.

Use one thread per search with at most four concurrent workers. For
example, run `ulimit -t 1800 -v 5000000 -f 65536` in a Bash subshell.
A failed search within a quotient gives no general nonexistence result.
