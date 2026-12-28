# Resuming the campaign

Start with `git status -sb`, `make CXX=g++-16 test` and [RESULTS.md](RESULTS.md).
The files in `runs/` and `.cache/` are optional. The user authorized pushes
to `origin work`. Do not post to any other service.

## Priority 1 · Balanced Zarankiewicz problem

One investigator, local only. See [plan](PLAN.md), [proof](docs/z18.md)
and [queue](queue/z18.md). Public comparison 196–204. Two independent enumerations give **196–200**. Replay
[the proof](docs/z18.md) including both extension searches. Run

```sh
mkdir -p runs/z18
make -j4 CXX=g++-16 test
make z18
clang++ -std=c++20 -O3 -mcpu=native solvers/z18_rect.cpp -o build/rect
g++-16 -O3 -std=c++20 -march=native verifiers/z18_rect.cpp -o build/rect2
python3 verifiers/z18_bound.py
for f in solvers/z18_B_partial.cpp verifiers/z18_prefix.cpp verifiers/z18_union.cpp; do
  clang++ -std=c++20 -O3 -mcpu=native "$f" -o build/$(basename "$f" .cpp)
done
m=problems/benchmarks/z18_4_196.txt
python3 solvers/z18_C_maps.py >runs/z18/maps
build/z18_prefix 7 8 runs/z18/all runs/z18/maps 0 27 < "$m"
build/z18_union 7 8 0 196 < "$m" >runs/z18/full
python3 verifiers/z18_expand.py runs/z18/maps runs/z18/all --compare runs/z18/full
```

M3 Pro 5P+6E, 18 GiB, 149 GiB free disk, initial memory_pressure -Q 49%
free. No Linux cgroups. Use single-thread jobs, ~9 concurrent, ~100 MiB
per union job. GNU for legacy bitset extensions. Avoid -DNDEBUG.
**Stopped on user request. No jobs running.** All evidence needed for 200
is in the repository. The two independent upper-bound checks completed
by component. Run the combined driver again after the shorter extension
proof and removal of a redundant slow positive search. The prior combined
secondary replay was interrupted on that positive control. All five saved
positive examples passed both direct tests. No paper yet. Prepare the
LaTeX draft and inspected PDF after replay. Recheck public sources first.

1. Highest priority next experiment is Z(17,12) at 121. Run
   `clang++ -O3 -mcpu=native -std=c++20 solvers/z18_121.cpp -o build/more`
   then `build/more 9` and `build/more 10`. The pilot before CLI cleanup
   excluded 9 in 10.93 CPU seconds (2620 cores, single program only).
   Case 10 stopped at 31 CPU seconds, restart from scratch. Any such
   matrix has minimum row at least 7 by Z(16,12)<=114 and minimum column
   9 or 10 by Z(17,11)=112 and averaging. Delete a minimum column.
   Every remaining six-row must be selected, hence three six-rows
   cannot already share three columns. Column deficits must fit the
   remaining weight. Cross-check independently before using either case.
   A better rectangular cap alone need not improve the square. Couple
   the degree profiles and load slack at weight 200 (total slack 20).
2. Seven deletions independently confirmed. See JOURNAL.md. Both C3
   (9,3) and (6,3) completed without leaves. Restart
   `build/z18_B_partial 6 6` from scratch (198 pass completed, 197
   interrupted after about 61 CPU seconds). No general symmetry assumed.
3. A through 11057, next 11058. B next 12020. Seek new construction
   methods spanning at least eight rows and columns. Keep A/B/C logs
   historical, one local investigator, no remote computation. Always
   update this file in each commit, fetch before pushing origin work.

## Completed · Order 207 solved — $M(16) = 209$

Order 207 is **solved** by [records/cyclic16.tsv](records/cyclic16.tsv)
(seed `8018`, trial `40,035`, batch size `512`, `--rare`, found by
worker slot `8000` after 16,315,035 logged batched trials across the
multi-conversation campaign). Together with the saved colourings for
orders 1–206 and 208 and the two independent 14-mark exclusions at 209,
this establishes **$M(16) = 209$**.

- Run `make verify16` to check all 208 orders (1–208) by both unordered
  sums and directed displacements.
- Run `python3 experiments/replay.py 207` to replay seed `8018` from
  `build/207.txt`.
- Run `make lean` to verify all 208 positive certificates in Lean 4.24.0,
  and `make lean209` to check the full unconditional theorem
  `Cyclic.firstFailure16 : FirstFailure 16 209`.
- Keep all 207 queues stopped. The [two-page paper](paper/cyclic16.pdf)
  and [LaTeX source](paper/cyclic16.tex) are in place. Run `make paper`
  to rebuild both cyclic papers.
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
now excludes or reduces every split with at most three minority pairs:
all 2,384 regions of size 52, all 17 of size 51, all 57 of size 78
(10/0/50 for 91/116/206), and all 42 of size 77 (5/0/41 for 91/116/206)
are independently verified, and two independent five-pair solvers
(`build/fivepairs207` and `build/checkfivepairs207`) rule out all 171
completions at 78 sites and all 126 completions at 77 sites. Only a
balanced four-four split (103 vs 104 sites) remains open for two
distinct affine involutions.

```bash
make library207 build/threepairs207 build/checkthreepairs207 build/fivepairs207 build/checkfivepairs207
build/threepairs207 --test
(
  ulimit -t 600 -v 2000000 -f 8192
  for u in 116 91 206; do
    build/threepairs207 "$u" <build/207.txt >"build/three-$u.txt" || exit 1
    cmp "build/three-$u.txt" "experiments/three-$u.txt" || exit 1
    build/checkthreepairs207 "$u" "experiments/three-$u.txt" <build/207.txt || exit 1
    build/threepairs207 "$u" --short <build/207.txt >"build/short-$u.txt" || exit 1
    cmp "build/short-$u.txt" "experiments/short-$u.txt" || exit 1
    build/checkthreepairs207 "$u" "experiments/short-$u.txt" --short <build/207.txt || exit 1
  done
  build/fivepairs207 experiments/three-{91,116,206}.txt <build/207.txt >build/five.tsv
  build/checkfivepairs207 experiments/three-{91,116,206}.txt <build/207.txt >build/checkfive.tsv
  build/fivepairs207 experiments/short-{91,116,206}.txt <build/207.txt >build/five-short.tsv
  build/checkfivepairs207 experiments/short-{91,116,206}.txt <build/207.txt >build/checkfive-short.tsv
  cmp build/five-short.tsv build/checkfive-short.tsv
)
```

Next consider a four-four split if feasible, and keep running unlogged
reflection seeds.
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

The search is complete. Use the replay command above for 207.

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
