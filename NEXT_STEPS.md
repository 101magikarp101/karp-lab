# Resuming the campaign

Start with `git status -sb`, `make test` and [RESULTS.md](RESULTS.md).
The files in `runs/` and `.cache/` are optional. The user authorized pushes
to `origin work`. Do not post to any other service.

## Priority 1 · Decide order 207

Run `make verify16` to check all orders through 206 and the separate
certificate at 208. A single sixteen-colour partition at 207 would
establish $M(16)=209$ using Gordon's published spectrum. Ruling out
every such partition would instead give $M(16)=207$.

At 207, Gordon excludes 14 marks. A colouring therefore needs fifteen
classes of size 13 and one of size 12. The [batched search](docs/cyclic16.md#reusing-the-first-two-pairs)
has recorded 1,675,000 trials at batch size 512 without a solution.
Batches can overlap. See the [summaries](experiments/reflect207.jsonl)
and [journal](JOURNAL.md). Seeds 2000–2005 and 2101–2103 completed.
The next seeds are 2201 (append `--dense` after 512 in the Bash block),
2006 (ordinary) and 2104 (--short-centre). The dense control on 2200
scored 16,384 proposals for 1,024 trials. Count only completed trials.
The seed 1811 control
(`build/reflect207 1811 1100 512 <build/207.txt`) took 3.27 CPU seconds
for 67,945,855 branches and 285,819 full unions on this EPYC.
The current host has two CPU equivalents and 8 GiB.

An entire partition must have [trivial affine stabilizer](docs/cyclic16.md#a-necessary-asymmetry-at-207).
Run `make build/invariant207 && build/invariant207`, then
`python3 experiments/affine207.py < build/207.txt` to cross-check.
The [partial order-11 check](docs/cyclic16.md#partial-orbits-of-eleven-full-rows)
excludes eight or more images. To replay after regenerating the library,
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
17 translation cosets with no valid complement. Seed 2005 completed without a cover.
Two reflection centres reduce to one by
[translation](docs/cyclic16.md#allowing-two-reflection-centres).

**Current experiment.** Both programs completed (13,12) and (132,3).
Both also completed (113,1), saved temporarily in
experiments/seven-113-1.tsv. Primary b=113 is finishing (113,10).
The independent check of (113,10) is also running. Combine both 113 blocks
into experiments/seven-113.tsv at completion. When one CPU becomes available,
run `(ulimit -t 1200 -v 1500000 -f 8192; make crosschecklibrary207)`
for the new independent orbit-completeness check. Keep the JSON
summary from build/distance-rows207.jsonl and confirm agreement
before recording it as verified. Test seven images of one order-11 orbit
with eight other full classes. On a clean build with the library,
run the following for b=13 then 132 then 113 (twice as many cases).
Skip any completed table already checkpointed to experiments/.
Save just the header and the rows with omitted mask of popcount four
in experiments/seven-$b.tsv, checking the other rows against partial11.tsv.

```bash
b=113
(ulimit -t 1200 -v 1500000 -f 8192
 build/partial11 4 "$b" <build/207.txt >"build/seven-$b.tsv")
```

Expect 52 data rows for each of 13 and 132 and 104 for 113.
Exit 2 means an eight-row extension may need checking with the
residual short class. Use a separate implementation to verify before
claiming a better bound. The previous Python checker only handles
0–3 omissions.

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

Run the following Bash block once per worker, changing the seed for
each. With four CPUs, use up to four workers. A 50,000-trial run should give a checkpoint in several minutes. Use a fresh seed for each new run.

```bash
(
  set -eC
  ulimit -t 1800 -v 3000000 -f 8192
  seed=2006
  mkdir -p runs/207
  out="runs/207/$seed"
  build/reflect207 "$seed" 50000 512 < build/207.txt > "$out.tsv" 2> "$out.json"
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

- Both [14-mark circular-distance exclusions](docs/obstruction.md#fourteen-marks-at-207-and-209)
  (`make crosscheck209` and `make crosscheck207`) are complete and logged in
  [experiments/distances209.jsonl](experiments/distances209.jsonl) and
  [experiments/distances207.jsonl](experiments/distances207.jsonl).
- Run `make lean lean-search`. Continue from
  [the proof outline](lean/README.md#work-in-progress-on-upper-bounds)
  to eliminate the external `SizeBound` hypotheses in Lean.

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

### Independent seven-image check in progress

After `make test` and library regeneration, check one anchor at a time
with the following block, changing `b h` to 13 12, 132 3, 113 1, 113 10.
The first three passed. Each output should
have 30 data lines, match the primary candidate counts, and end every
line with zero (no eight-clique). Keep the primary counts and log the independent
comparison in JOURNAL.md. The driver checks counts against primary
tables already saved in experiments/.

```bash
b=113 h=10
(ulimit -t 60 -v 1500000 -f 8192
 time python3 experiments/checkseven.py "$b" "$h" >"build/check-$b-$h.tsv")
```

The CPU limit applies separately to each invocation of the verifier.
