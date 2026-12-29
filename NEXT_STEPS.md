# Resuming the campaign

Start with `git status -sb`, `make test` and [RESULTS.md](RESULTS.md).
The files in `runs/` and `.cache/` are optional. The user authorized pushes
to `origin work`. Do not post to any other service.

## Priority 1 · Balanced Zarankiewicz problem

One investigator, local only. See [plan](PLAN.md), [proof](docs/z18.md)
and [queue](queue/z18.md). The verified interval is **196–197**. The remaining question is whether
a 197-one square exists. The [new upper bound](docs/z18.md#excluding-weight-198)
closes the regular case and the last degree-twelve edge weights. The
[two-page note](paper/z18-bound197.pdf) can be rebuilt with `make paper`.
Preserve the 196-one certificate and verify any improvement with both
matrix checkers.

### Start here · 29 December 2026 CST (paused cleanly, no jobs running)

**Huge progress — Solver A is 95%+ done proving $z(18,18;4,4) = 196$!**
Proving just `P(10) ≤ 102` and `P(11) ≤ 109` drops `basic_pairs` in `verifiers/z18_degree197.py` from `10,710` straight to **`0`** (without touching load 119!).

**Completed on Solver A & pushed to `origin work`:**
- **Load 103 (`P(10) ≤ 102`) — CLOSED on Solver A**:
  - Max rows 8, 9, 10 already doubly excluded (`experiments/z18/load103-at197.tsv`).
  - Tasks `653` & `655` (all **95 / 95** raw depth-5 tasks): **0 completions** across `52,232` packing survivors / `29,988,704` leaves (`experiments/z18/load103-tail-mac.tsv`).
- **Load 110 max-row-8 (`--min-column 8`) — CLOSED on Solver A**:
  - Batch 1: **80 / 80** (`experiments/z18/load110-mc8-batch1.tsv`, 0 packing survivors).
  - Batch 2: **70 / 70** incl. `638` & `640` (`experiments/z18/load110-mc8-batch2.tsv`, `14.1M` leaves, 0 packing survivors).
  - Batch 3 tail (10 slow depth-5 tasks split into 314 depth-6 subtasks via `packQ()`): **314 / 314** (`experiments/z18/load110-d6-complete.tsv`, **`148,988,120` leaves**), **sole survivor `4222` proved `empty`** by `complete11` (`experiments/z18/load110-d6-4222-result.tsv`).
- **Load 110 max-row-7 (`--min-column 8`)**:
  - **`pair ≥ 6`** (`p=7` and `p=6`): **EXCLUDED in 5.67 s** (`solvers/z18_110_m7_pair6.cpp`, `experiments/z18/load110-m7-pair6.txt`, `272,609` leaves, 0 packed).
  - **`pair ≤ 5`** (`solvers/z18_110_m7_pair5.cpp`, `avoid5` + `packQ` + depth-6 canonical splitting: `36,298` raw → **`1,730` canonical**): **1,165 / 1,730 done** (`experiments/z18/load110-m7p5-d6-partial.tsv`, **`368,796,962` leaves, `0` packing survivors**). **565 tasks left** (`experiments/z18/load110-m7p5-d6-todo.ids`).
- **Key speedup committed**: `packQ()` in `solvers/z18_anchor_mt.cpp` (forbidden-quadruple bitset-OR adjacency) cut `tPack` by **3.1×** (`13.68 s → 4.39 s`, verified byte-for-byte SHA-256 on load-103 task `149`).
- **Extra lower-bound checks pushed**: New symmetric **`z2_6_sym`** 12-conflict basin (`experiments/z18/197-z2_6_sym.txt`, degree `{10:1, 11:17}`, row pair `{4:1, 5:7, 6:74, 7:71}`); all 240 unique cyclic $17\times 17$ $k=10$ matrices + 1 border ruled out (`maxSum=18 < 26`).

**Exact resume command (565 remaining `m7p5_d6` tasks, 0 repeated work):**
```bash
clang++ -O3 -mcpu=native -std=c++20 -pthread -DSPLIT_D=6 solvers/z18_110_m7_pair5.cpp -o build/m7p5_d6
mkdir -p runs/z18/m7p5_d6
xargs -P 10 -n 1 bash -ec '
  i=$1; p=runs/z18/m7p5_d6/$i
  build/m7p5_d6 --threads 1 --list-cores --receipts --tasks "$i" "$((i+1))" >"$p.out" 2>"$p.err"
  grep -q "^done-task" "$p.err"
  cat "$p.err" | grep "^done-task"
' _ <experiments/z18/load110-m7p5-d6-todo.ids
```
After those 572 finish:
1. Run `complete11` (`solvers/z18_complete_ten.cpp -DCORE_WIDTH=11`) on any task with `packing_survivors > 0` (`.out` already contains every survivor because of `--list-cores`).
2. If all are `empty`, **Solver A has closed both `load 103` (`P(10) ≤ 102`) and `load 110` (`P(11) ≤ 109`) → `basic_pairs = 0` in `verifiers/z18_degree197.py`!**
3. **Required before claiming $z(18,18;4,4) = 196$ (`AGENTS.md`)**: run **independent Verifier B** (`verifiers/z18_anchor.cpp`, reverse-order `fours[]`/`used[]`/`compatible()`, or a batched Metal GPU leaf filter for speed) on `load 103` (`653, 655`) and `load 110` (`max-row-8` & `max-row-7`, `--min-column 8`), and verify `verifiers/z18_degree197.py` with `CAP[10]=102, CAP[11]=109` outputs `0` pairs. A multithreaded, task-split independent Verifier B preserving `verifiers/z18_anchor.cpp`'s `fours[]`/`used[]`/`covers[]`, reverse-order `choose()`, and direct `compatible()` algorithms is committed at `verifiers/z18_anchor_B_mt.cpp` (compiled cleanly with `g++ -O3 -march=native -std=c++20 -pthread -Wall -Wextra`, not yet run).
- **Paused cleanly (29 Dec 2026 ~20:07 UTC, no jobs running)**: 7 tasks completed this session (`4206, 4207, 4209, 4290, 4291, 4292, 4295`, all `0` survivors, **+61.8M leaves**). Measured Xeon throughput is ~`6,300` leaves/s/core (~`25,000` leaves/s on 4 vCPUs). `4289` was in flight when paused and remains in `todo.ids`. Also confirmed `verifiers/z18_degree197.py` gives **`basic_pairs = 0`** with `CAP[10]=102, CAP[11]=109`.

### Previous handoff · 29 December 2026 CST (historical)

**196–197 remains open.** A 197-one witness settles it. An upper proof
must exclude every surviving case. No jobs left running. This section
supersedes old launch instructions and seed numbers below.

**Keep the exact searches. Change the construction strategy.** A
hypothetical 197 square has at least ten vertices attaining a load cap.
Load counts ones on the neighbours of the chosen vertex after deleting
that vertex. Exhausting the three possibilities (degree, load) = (10,103),
(11,110), (12,119) would rule out 197. They need not all occur in one
square. A packing survivor still needs an actual square completion.
The near-regular profile with one ten per side is closed. All 231855
corner representatives are covered, including the earlier strip replay.

1. **Finish load 103 first.** Only canonical depth-four tasks **653 and
   655** remain in [149,845). The [Mac receipts](experiments/z18/load103-mac.tsv)
   cover 375 depth-four tasks plus all 23 children of task 148. Both
   outstanding tasks were interrupted. Their first 12000 emitted cores
   each were rejected, not counted among 26437 fully checked cores.
   Split by the first four masks to avoid repeating another long run.
   The depth-five map is raw so no further symmetry proof is needed.
   Use a fresh directory, never reuse a partial result as a receipt.

```bash
mkdir -p build runs/z18/tail
for d in 4 5; do
  clang++ -O3 -mcpu=native -std=c++20 -DANCHOR_SPLIT_DEPTH=$d solvers/z18_anchor_mt.cpp -o build/a$d
  build/a$d 103 7 1 197 --task-map >build/map$d
done
awk 'NR==FNR {if($1==653 || $1==655) p[$2,$3,$4,$5]=1;next} ($2,$3,$4,$5) in p {print $1}' build/map4 build/map5 >build/tail.ids
clang++ -O3 -mcpu=native -std=c++20 solvers/z18_complete_ten.cpp -o build/complete10
xargs -P 9 -n 1 bash -ec '
 i=$1; p=runs/z18/tail/$i
 build/a5 103 7 1 197 --min-column 7 --list-cores --receipts --tasks "$i" "$((i+1))" >"$p.out" 2>"$p.err"
 grep -q "^done-task" "$p.err"
 build/complete10 "$p.word" 3000000 <"$p.out" >"$p.result"
' _ <build/tail.ids
python3 experiments/z18_mac_receipts.py runs/z18/tail >build/tail.tsv
```

   Compare every ID to tail.ids and counts to done-task. Check any
   word with both matrix verifiers. Rerun unknowns at higher limits.
   Independently cross-check before promoting a cap. If 103 is excluded,
   substitute 102 at ten in a copy of the degree screen and rerun it.
   This also forces minimum column eight at load 110 (110 minus 102).
2. **Load 110, maximum row eight.** The [depth-five receipts](experiments/z18/load110-depth5-mac.tsv)
   cover [138,141), [143,155), [184,224), all with zero packs. Together
   with prior [141,143) this closes old tasks 64,65,70. Resume raw
   depth five [452,469), [480,482) and canonical depth four [136,229).
   Interrupted depth-four 137–139 and depth-five 452–455 have no verdict.
   Use -DELEVEN, 110 8 1 197, minimum column seven until 102 is proved,
   and -DCORE_WIDTH=11 for completions. Maximum seven is still open.
3. **Alternative upper routes.** Load 119 is the other necessary branch.
   Prioritize the corner and wing reductions below. Use the degree-class
   screening to target the cheapest remaining cases. Try conditioning on
   two tight vertices simultaneously, bounding their common neighbours
   before generating whole strips. Validate pruning against small
   unrestricted controls. This is a proposal, not a proved reduction.
4. **Pivot GPU work now.** Original and asymmetric runs repeatedly
   reached 12 conflicts. More identical annealing schedules have weak
   evidence of payoff. Seed 15005 on 197_a/197_d finished at 16. GPU4
   seed 15006 was stopped, with [12 conflicts](experiments/z18/197-mac15006.txt)
   by direct recount. Next seed 15007. Try SAT repair on this matrix
   using the union of conflicting cells plus a movable boundary, enlarge
   on infeasibility, and allow row and column margins to change. A local
   UNSAT verdict is not global. Compare distinct basins by both row and
   column intersection histograms. Alternatively use Metal as a batched
   filter on exact support tests, retaining a CPU replay for exclusions.
5. Keep jobs small enough for frequent receipts and push to origin work
   after each batch. The forced-prefix triple bitsets cut CPU time from
   19.16 to 9.40 s on tasks 2243–44 and from 65.59 to 57.02 s at width
   eleven on 139–140. Direct support generation cut 18.94 to 15.98 s
   on task 527. All control outputs matched. Keep the original GPU
   kernel, the alternate loss loop was slower.

### Current CPU target · Weight 197

The near-regular primary range is complete. The earlier column-only strip receipts have been cross-checked. Continue load 103 using the task ranges below.
Metal seed 15003 finished at 21 conflicts. Seed 15005 launched on 197_a/197_d.

```bash
mkdir -p runs/z18
make z18
(ulimit -t 300 -v 2300000 -f 16384
  build/z18_4 --target 197 --seed 15002 --mode free --lambda 4 --seconds 120 \
    --init problems/benchmarks/z18_4_196.txt --out runs/z18/197-15002.txt)
```

Choose an unlogged seed. Use the [construction history](queue/z18-A.md)
for continuation settings and previously observed minima. A candidate
must pass both `python3 verifiers/z18_4.py --min-weight 197` and
`build/check_z18_4 --min-weight 197`, each with the candidate path.
A search that still contains a forbidden rectangle provides no certificate.
The first [four CPU runs](experiments/z18/construct197-cpu.jsonl)
did not find a witness. Flex seed 11057 tied the previous best
at [12 forbidden rectangles](experiments/z18/197-flex-11057.txt).
The next unused flex seed is 11058. The free-run seed 15002 completed 390,028,800 steps with best
432 forbidden rectangles. The next unused free seed is 15003.

The [repair receipts](experiments/z18/197-repairs.tsv) cover
mixed row and column SAT neighbourhoods and exact three-line
redistribution. The three-line sweep found no improving move.
The four-line trial used a focus and node limit. It does not
exclude other four-line moves.

Two exact algorithms now exclude a weight-197 completion
after arbitrary replacement of any two through six rows,
or any two through six columns, of the 196-one benchmark.
A separate exact search checked all 324 one-row/one-column
blocks and 5,508 two-row/one-column blocks in both directions.
The optional --other flag seeks a new row multiset at the
same weight. All five-line groups were empty for this test.
Replay with:

```bash
g++ -O3 -march=native -std=c++20 solvers/z18_replace_rows.cpp -o build/z18_replace_rows
g++ -O3 -march=native -std=c++20 verifiers/z18_replace_rows.cpp -o build/check_z18_replace_rows
m=problems/benchmarks/z18_4_196.txt
(ulimit -t 900 -v 2000000; build/z18_replace_rows "$m" 6 197 0 37128 runs/z18/197-replaced6.txt) 2>runs/z18/197-replaced6.log
(ulimit -t 900 -v 2000000; build/check_z18_replace_rows "$m" 6 197 0 37128) >runs/z18/197-replaced6-cross.log
```

For lines 2 through 5, the exclusive limits are 306, 1632,
6120, and 17136. Only a result with a full group range is
exhaustive. A positive must pass both matrix checkers. See the
[receipt summary](experiments/z18/197-benchmark-replacements.tsv).

For SAT, install `python-sat` and use `solvers/z18_sat.py`.
The flags `--near`, `--free-rows`, `--free-columns` and
`--preserve-margins` describe a repair region. The flag
`--regular-defects` specifies the numbers of degree-twelve
vertices on the two sides when all degrees are ten through
twelve. Use `--max-rectangles` only to improve an intermediate
matrix. A nonzero count never certifies a lower bound.

For the exact route, the [completed load-104 search](docs/z18.md#a-width-ten-restriction-at-weight-197)
gives a cap of 103 at weight 197. At least ten vertices must
attain one of the caps (10,103), (11,110), or (12,119).
Every degree lies from 7 through 15. A degree-seven vertex
rules out degree 15 as well. See the
[slack restrictions](docs/z18.md#extra-restrictions-on-extreme-degrees)
and the [degree-sixteen proof](docs/z18.md#excluding-degree-sixteen).
Run `python3 verifiers/z18_degree197.py --pairs runs/z18/profile-pairs.tsv`
for the 8,636 ordered-up-to-transpose profile pairs surviving
the local and degree-class flow constraints.
For load 103 at weight 197, max row sizes 8–10 are excluded.
The [first max-seven core](experiments/z18/load103-first-core.txt)
passed the excess-four relaxation. Enumerate this branch with
`build/anchor197 103 7 1 197 --list-cores` and
`build/check_anchor197 103 7 197 --list-cores`. An admissible
packing at this stage still needs a full-square completion.
Compile `solvers/z18_complete_ten.cpp` and run
`build/z18_complete_ten runs/z18/candidate197.txt 3000000 <cores.tsv`.
The [first checked prefixes](experiments/z18/load103-completion-prefix.tsv)
returned no completions. Use only complete 17-mask lines from a
partial enumeration. A per-core `unknown` needs another check.

Each column of a load-103 core has at least seven marks:
deleting it leaves a 17-by-9 rectangle with at most 96.
The unfiltered primary run completed depth-four tasks [0,148)
and stopped inside task 148. The completion checker rejected all
3,030 cores in the closed range and all 1,001 additional cores
emitted by task 148. It also rejected all 1,142 cores emitted
by the interrupted verifier run. The canonical restart yielded
another 748 checked cores in task 148 before it was stopped.
All 23 subtasks finished, with 1894 cores rejected. Replay with `-DANCHOR_SPLIT_DEPTH=5` and run
`103 7 1 197 --min-column 7 --list-cores --receipts --tasks 2242 2265`
in small, separately scheduled ranges. These 23 raw depth-five
tasks cover depth-four task 148. Continue after it with
`103 7 1 197 --min-column 7 --canonical --list-cores --receipts --tasks 149 845`
on the depth-four build. Only a `done-task` receipt certifies
a completed later task.

A separate route starts with eleven neighbours of load 110.
Compile `solvers/z18_anchor_mt.cpp` with `-DELEVEN` and run
`build/eleven197 110 8 1 197 --min-column 7` before tackling the
maximum-seven branch. Every column has at least seven marks
because removing it leaves a ten-neighbour core of load at
most 103. The [two exact checks](experiments/z18/load110-at197.tsv)
exclude maximum row sizes 9–11. The minimum-column option
now initializes the counts from its fixed prefix. Run
`make z18-anchor-check` to compare the filtered and unfiltered
core lists on a retained positive control.
The long unindexed maximum-eight run reached its CPU limit
without a verdict. The indexed canonical run accepts
`--receipts --list-cores`. Its [0,30) pilot finished with
393,244 leaves and 387,791 cores having a size-eleven support.
No core admitted excess six. The [30,60) batch finished with
63,689 leaves and zero packs. The full raw task table has 229
indices, with 141 canonical. Of the canonical tasks in [60,132),
49 completed with no packing survivor. Tasks 64, 65 and 70
still need work. Use the [per-task receipts](experiments/z18/load110-max8-shards.tsv)
and `--canonical --task-map` to select work. The attempted
150-second runs for tasks 132, 133 and 135 also timed out.
Use depth five or six for those subtrees.

The exact integer degree-class model enumerates each possible
neighbour-count vector. The 499 profile pairs with maximum degree
15 yielded 364 infeasible systems, 100 relaxed feasible systems
and 35 time limits. See
[the verdicts](experiments/z18/197-degree15-patterns.tsv).
Run `python3 verifiers/z18_degree197_patterns.py build/degree197-pairs.tsv --maximum-at-least 15 --maximum-at-most 15 --milliseconds 900`.
The input is the 8,636-pair list from `z18_degree197.py`. Follow up
with `--indices file --strong-unions --milliseconds 2000` on the
remaining indices. Both this and the broader maximum-14 screen
remain incomplete.

For the near-regular degree pair (one ten on each side), choose
a heaviest edge incident to a full-degree column missing the
short row. Two searches now exclude weights 57 through 62.
The [receipts](experiments/z18/197-nearregular-corners.tsv)
record the exact counts. At weight 56
one can choose a corner with convex column penalty at most six,
reducing the table from 2,074 profiles to 1,220. The packed
selection is enumerating that reduced table.

Generate the profiles using
`python3 verifiers/z18_nearregular_profiles.py weight`
(add `--representative` only at weight 56). The corner checker
`build/check_z18_corner_nearregular` is
`verifiers/z18_corner_profiles.cpp`. Its packed mode is
`10 --packed`. Group the outputs by row and column relabelling
using `verifiers/z18_edge_group.py` or compile
`verifiers/z18_edge_group.cpp` for the same coverage. The two
groupers agree on all 235 weight-58 corners and the first
20,000 corners of the weight-56 packed list.

The final compressed 56-mark table in `experiments/z18/`
contains 231,855 representatives from the packed enumeration
of 1,216,578 ordered corners. A separate verifier checked all
permutation maps. The decompressed representative table SHA-256 is
`59f54c2c0e070b23c16d32fe40e5ca971a3eec05d9ebaed7bfc26fd5015bbe01`.
It extends the earlier 101,042-representative prefix exactly.
The independent column-triple corner enumeration with prefix
pruning can replay the same 1,220 profiles. Compare corner
classes by grouping the union of both outputs, rather than
comparing the raw lists, because prefix pruning can select a
different member of each orbit.

The [shard receipts](experiments/z18/197-nearregular-shards.tsv)
record completed ranges. Weight 57 is fully closed. At weight 56
the broad search covered [0,154290) and the least-anchor
search covered [154290,231855). Both finishers rejected all 111,023
retained strips from the last 12,615 corners. Use the
column-capacity replay wherever the broad receipts have only a
column-pair check. After compiling the binaries below, replay with

```bash
mkdir -p runs/z18
gzip -dc experiments/z18/197-nearregular56-distinct.tsv.gz >runs/z18/corners56.tsv
bash experiments/run_z18_nearregular_shards.sh runs/z18/corners56.tsv \
  56 219240 231855 --least-anchor >runs/z18/nearregular56-final.log
```

The primary seven-line repair of the 196 benchmark has been
started with total range [0,63648). The [0,20) canonical
load-103 pilot completed with no packing survivors; its raw
depth-four table has 845 tasks, 460 canonical. The fixed-profile
SAT pilot at index 8008 of the degree-pair table has no saved verdict.
Install `python-sat` in the environment and use
`python3 solvers/z18_sat.py --profile build/degree197-pairs.tsv 8008 --conflicts 450000 --out runs/z18/197-profile8008.txt`.

Compile the C++20 sources with `-O3 -march=native`. Use
`build/check_z18_nearregular_strip` and
`build/check_z18_nearregular_columns` from the corresponding
`verifiers/z18_regular_*.cpp` files. The completion binaries are
`build/z18_nearregular_finish` from the solver and
`build/check_z18_nearregular_finish` from the verifier, both
from `z18_regular_finish.cpp`. The
[shard driver](experiments/run_z18_nearregular_shards.sh)
takes the representative table, corner weight, start and end.
Its default compares both strip lists. Pass `--columns-only`
for the faster column enumeration, with both completion checks,
then replay its receipt logs using
`bash experiments/crosscheck_z18_nearregular_shards.sh receipt.log`.
The replay uses the four-row capacity strip model. After reset,
if local files are unavailable regenerate the covered strips
before replaying their exact lists.

For the optimized tail, compile `verifiers/z18_nearregular_anchor.cpp`
as `build/z18_nearregular_anchor` and pass `--least-anchor` to
the shard driver. Least-anchor receipts count the retained
strips. The corresponding `.anchors` log records the raw and
retained counts. Choosing a least anchor changes the number
of strips without changing square coverage.

The alternative width-eleven depth-five build uses
`-DANCHOR_SPLIT_DEPTH=5` together with `-DELEVEN`. It has
1,211 raw tasks for the maximum-eight load-110 case. The heavy
old task 64 splits into [138,143). In the unfiltered depth-five
order [141,143) is already complete with 18,024 leaves and no
pack. Continue [138,141) without the canonical filter to cover
its remaining children. Tasks 65, 70, 132, 133 and 135 map to
[143,155), [184,224), [452,457), [457,469) and [480,482),
respectively.

The seeded fixed-margin CPU trial with seed 15101 finished
210 wall seconds with no improvement on its 17-rectangle
start. It keeps four degree-12 vertices on each side. Its
`--init` matrix is the benchmark with zero-based entry (6,6)
changed to one. Compile `solvers/z18_switch_A.cpp`. The
maximum-15 model now accepts `--mixed-four` to count four-sets
of every degree composition. Use `--brute-patterns` to
cross-check the count-vector generator on selected indices.

For profiles entirely in 10--12 with at least nine degree-twelve
vertices in total, the signed load equations force a
degree-twelve--degree-twelve edge. For a tight degree-twelve
anchor, the necessary packing target is excess six. Compile
both `solvers/z18_119_d4.cpp` and
`verifiers/z18_119_d4_B.cpp` with `-DREQUIRED_EXCESS=6`.
The maximum-nine branch has no completed receipt. A possible
pack is a relaxation and requires a full square check.
The general width-twelve builds with `-DTWELVE` and
`--min-column 9` independently excluded load-119 row
maxima 10–12 at weight 197. See the
[receipts](experiments/z18/load119-at197.tsv).

The weight-56 broad follow-up is finished through index 157874
under the primary list mode. The least-anchor driver now covers
the middle [157874,166578) and upper [166578,231855) intervals
with both strip algorithms, keeping the completed broad work.

### Earlier upper-bound computations

The instructions below preserve the earlier computations for replay,
including commands from the macOS campaign. Treat their queue status
as historical. The weight-198 search is complete.

```sh
mkdir -p runs/z18
make -j4 CXX=g++-16 test
make z18
clang++ -std=c++20 -O3 -mcpu=native solvers/z18_rect.cpp -o build/rect
g++-16 -O3 -std=c++20 -march=native verifiers/z18_rect.cpp -o build/rect2
clang++ -std=c++20 -O3 -mcpu=native solvers/z18_121.cpp -o build/more
clang++ -std=c++20 -O3 verifiers/z18_profiles.cpp -o build/profiles
clang++ -O3 -mcpu=native -std=c++20 solvers/z18_regular.cpp -o build/parts
g++-16 -O3 -march=native -std=c++20 verifiers/z18_regular.cpp -o build/independent
python3 verifiers/z18_199.py
# Separate benchmark-distance replay (not needed for 199):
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
[Earlier note](paper/z18.pdf) and [source](paper/z18.tex) give the upper bound 198. Rebuild
with make paper. See docs/z18.md for the individual proof checks.

### Linux CPU restart

Check `/sys/fs/cgroup/cpu.max` and `/sys/fs/cgroup/memory.max`
before scheduling workers. The latest EPYC instance has four CPUs
and 16 GiB of RAM. Use GNU C++20 with `-O3 -march=native -pthread`.
The commands below run without Metal.
The reference A run completed tasks [0,500) for maximum eight,
with zero leaves. B completed maxima 12, 11 and 10 with zero leaves.
The original full B run for maximum nine had no checkpoints
and was stopped after about 950 reported CPU seconds without a
verdict. Restart using the new ranges. The verifier now also supports
half-open ranges and per-task receipts, e.g. append 0 100 to its
arguments for the first one hundred reverse-order tasks.
The completed B9 range is [0,1200), with 598 leaves and no pack.
Resume B9 from 1200. Verifier B first7 mode 1 finished with no pack. Mode 2 stopped without a verdict and mode 0 has yet to run. A padded vector prototype and outside-12 feasibility prototype
completed [210,220) in about 79 CPU seconds each with zero leaves,
already covered by the first 500. The buffer-reuse comparison was
stopped to give CPU time to new ranges. Continue the uncovered ranges
of A after those benchmarks. The single-swap run completed [500,1000) in ten blocks, with
1,106 leaves and no pack. Resume at 1000 in blocks of 50. The committed full canonical rule keeps 1,233
of 2,632 depth-four tasks. It uses the same original indices and
prints completed-task receipts. Example restart commands:

```bash
mkdir -p build runs/z18
g++ -O3 -march=native -std=c++20 -pthread solvers/z18_119_d4.cpp -o build/z18_119_d4
g++ -O3 -march=native -std=c++20 -pthread verifiers/z18_119_d4_B.cpp -o build/z18_119_d4_B
(ulimit -t 900 -v 2000000; time build/z18_119_d4_B 9 1 1200 1250) >runs/z18/B9.log 2>&1
(ulimit -t 900 -v 2000000; time build/z18_119_d4 8 1 1000 1050 --canonical) >runs/z18/A8-1000-1050.log 2>&1
```

The alternative maximum-eight solver separates row intersections
at most five from a selected pair with intersection six. The latter
uses six choices of nonincreasing anchor sizes between six and
eight. All 327 tasks for (8,8) finished with zero leaves. All 14 tasks
for (6,6), with at least two size-eleven columns, also finished with
zero leaves. Other six-intersection branches and the full
intersection-at-most-five run are active. Individual negative
receipts are in `experiments/z18/load119-overlap-receipts.tsv`.
The task counts for pairs (8,7), (8,6), (7,7), (7,6), and (6,6)
are 321, 180, 143, 78, and 14. For any missing index interval,
use `8 1 begin end --pair-six a b --min-eleven 2`. Its numeric task indices are specific to the
pair sizes. The full 17-row matrix of any positive core is now
printed for verification. Example restart commands:

```bash
(ulimit -t 900 -v 2000000; time build/z18_119_d4 8 1 50 327 --pair-six 8 8) >runs/z18/A8-pair88.log 2>&1
(ulimit -t 900 -v 2000000; time build/z18_119_d4 8 1 1000 1050 --pair-at-most-five) >runs/z18/A8-pairs5.log 2>&1
```

It suffices to choose an anchor with at least two degree-12
neighbours. The `--min-eleven 2` suffix limits a run to that
necessary subcase without changing task indices. For the
intersection-at-most-five run, compare prefix masks from
`build/z18_119_d4 8 1 --task-map` with those from
`build/z18_119_d4 8 1 0 1391 --pair-at-most-five --task-map`.
The second map has 625 canonical prefixes, the first 169 of
which have original indices below 1000, already covered. The
first uncovered index in the new numbering is 369, mapping to
original index 1024. Resume the current 100-task batches with
`8 1 369 469 --pair-at-most-five --min-eleven 2` and then use
the first unfinished range. The separate [1000,1050) control
completed with 37 selected tasks and no leaves.

Count only completed half-open ranges. For the 11-regular case, use
[the edge anchor](docs/z18.md#an-edge-anchor-in-the-11-regular-case).
At least one 10 by 10 block has weight at least 56 and avoids an
all-one 3 by 3. Both checks exclude 61 and 62. Some block therefore has weight 56
through 60. The first search found viable degree-profile counts
1, 1 and 10 at weights 60, 59 and 58. At 57 and 56, 37 and 147 profile pairs survive out of 11,026 and 18,336.
Saved all 2 and 10 ordered representatives at weights 60 and 59,
respectively, in experiments/z18/edge-all*.tsv. Reproduce or resume per weight as follows.

```bash
g++ -O3 -march=native -std=c++20 solvers/z18_regular_edge.cpp -o build/z18_regular_edge
w=58
python3 verifiers/z18_regular_edge.py --weight "$w" >build/edge"$w".in
(ulimit -t 360 -v 2000000; build/z18_regular_edge <build/edge"$w".in) >runs/z18/edge"$w".tsv
(ulimit -t 180 -v 1000000; python3 verifiers/z18_regular_edge_check.py)
```

Each output row gives profile index, visits, existence flag and
one witness when found. A profile can admit multiple blocks.
Check the parity reduction with python3 verifiers/z18_degree_classes.py.
A separate whole-square Boolean search using libz3 is active at 60. Both 60-one cores returned unknown in default and finite-domain runs.
Reproduce with python3 solvers/z18_regular_complete.py
experiments/z18/edge-all60.tsv --seconds 120 --output runs/z18/regular198.txt
under ulimit -t 350 -v 2000000. Check SAT witnesses with both
benchmark verifiers. An unknown status does not exclude a corner.

The first strip search on the weight-60 blocks is running. Resume
with:

```bash
g++ -O3 -march=native -std=c++20 solvers/z18_regular_wing.cpp -o build/z18_regular_wing
(ulimit -t 240 -v 2000000; build/z18_regular_wing <experiments/z18/edge-all60.tsv) >runs/z18/wing60-next.tsv
```

Repeat with 59 if feasible. Each line reports one finished block, its
search nodes and its possible strip count. A surviving strip must
still be joined with the transposed strip and bottom-right block.
Use `build/z18_regular_edge --all` on a profile list to emit all
ordered representatives before testing strips at lower weights.

The fast 197 mode places the degree-ten row last. It replayed all
256 saved right strips in 0.039 user seconds versus 23.024 with
the cached first-row mode, no solution. The 60-one runs are complete. At corner weights 59 and 60,
two programs agree on 386 and 1,296 strips per representative.
The two 60 representatives are isomorphic, as are the ten 59
representatives within their weight. Both completion programs
reject every strip. A second corner-list run matched both weights exactly. For the
regular case only maximum corner weights 56, 57 and 58 remain
under the completed first corner enumeration. At weight 58 the first enumeration produced 179 blocks from ten
viable profiles. Their 47 representatives and maps are saved in
experiments/z18/. The row-based check produced 13,160 strips.
The first completion search rejected them all both at 198 and in
the one-defect 197 model. The second corner, strip and completion checks for 58 all matched.
The remaining regular cases have maximum corner weight 56 or 57.

At weight 57, two corner enumerations agreed on 10,559 ordered
blocks, reduced to 2,010 representatives. The first strip enumeration
found 60,872 strips. Both regular completion checks and the 197
variant rejected all 60,872 strips. The transposed traversal also finished, excluding all 30,322 strips. The corner
representatives are in experiments/z18/edge-distinct57.tsv. At weight 56, 132 feasible heaviest profiles
gave 826,489 ordered blocks. The independent negative check on the
other 121 profiles completed with zero blocks. Grouping completed with 146,688 representatives. The 56 strip checker now has optional --reorder, which
selects a static row order by corner intersection counts and restores
original row labels in emitted strips. It reduced 128 test cases
from 1,373,139 nodes to 559,287, with all counts zero. Use --list
--reorder for the 56 queue. The --pair-budget option is an additional
necessary condition and was slower on the first sample. It remains
disabled by default. Reproduce the profile filter with
python3 verifiers/z18_regular_edge.py --heaviest --weight 56.
Retain the viable profiles by the first-existence run, then enumerate
with verifiers/z18_corner_profiles.cpp and group using
verifiers/z18_edge_group.py. Run the strip checker on representatives.
Do not assume every profile or strip supports a full square.

See experiments/z18/edge56-ranges.tsv for the completed 56 shards.
Primary weight-56 coverage is complete. All 146,688
representatives produced 192,255 strips. Both the regular and
one-defect primary completion runs returned zero squares.
The independent completion verifier also rejected all 192,255
strips. The nonregular weight-198 cases are now the priority.
The compressed 56 representative table fixes
indices across resets. Its uncompressed SHA-256 is
8603b68671a5a0a852fd1075ffa9a1e4b4234b4144d25f33cbcaee428088ed55.

```bash
mkdir -p build runs/z18
gzip -dc experiments/z18/edge-distinct56.tsv.gz >build/edge56-full-distinct.tsv
g++ -O3 -march=native -std=c++20 verifiers/z18_regular_strip.cpp -o build/check_z18_regular_strip
g++ -O3 -march=native -std=c++20 solvers/z18_regular_finish.cpp -o build/z18_regular_finish
make build/check_z18_4
(ulimit -t 900 -v 2100000 -f 32768; bash experiments/run_z18_regular_shards.sh 106496 110592 --orient)
```

With --orient, transpose a corner if the degree constraints predict
fewer strip arrangements. It preserves all candidate square classes
and the original indices.

Run one strip process per CPU and use disjoint ranges. The shard
script emits only completed ranges with their strip totals. The
program enumerates ordered strips at 198 and then tries both the
regular and near-regular completions.

Independently check the strip counts with
`g++ -O3 -march=native -std=c++20 verifiers/z18_regular_columns.cpp -o build/check_z18_regular_columns`.
Feed each saved `.corners` file to the checker and compare its last
field per corner with the number of lines for that index in the
corresponding `.strips` file. Both weight-60 controls give 1,296
strips. All 104,448 per-corner counts in the saved snapshot
matched. The checker now accepts --list. Compare complete strip
lists via `python3 verifiers/z18_strip_compare.py row.strips column.strips`.
Exact strip lists matched for [0,121856) and [145408,146688).
For [139264,145408), the independent column traversal and completion
checker matched all six recorded shard totals, and rejected every
strip. Independent completion now covers [0,146688). To extend
exact strip list comparison, regenerate both lists for shards in
[121856,145408). The `.in` files contain each strip and its corner
for the independent `build/check_z18_regular_finish`, built from
`verifiers/z18_regular_finish.cpp`. This verifier now tests only the
newly saturated column quadruples at each recursive step. On
1,500 strips from shard [139264,140288), all verdicts and node
counts matched the older check. CPU time fell from 29.75 to 13.11
seconds on the EPYC.

From a clean checkout, reproduce a pipeline under Bash:

```bash
mkdir -p build runs/z18
g++ -O3 -march=native -std=c++20 solvers/z18_regular_finish.cpp -o build/z18_regular_finish
(
  ulimit -t 900 -v 2000000 -f 16384
  python3 solvers/z18_regular_strip_sat.py experiments/z18/edge-all60.tsv \
    --limit 4096 --seconds 20 >runs/z18/strips60.tsv
  awk 'NR==FNR { c[FNR-1]=$0; next } { i=$1; $1=""; print c[i] $0 }' \
    experiments/z18/edge-all60.tsv runs/z18/strips60.tsv >build/finish60.in
  build/z18_regular_finish --197-last <build/finish60.in >runs/z18/finish197.txt
)
```

Omit --197-last for the regular completion test. Rerun with
experiments/z18/edge-all59.tsv or experiments/z18/edge-first58.tsv
and distinct output paths to vary the corners. A SAT enumeration
ending with unknown has only sampled strips. Verify positive
words by both benchmark checkers. The k=3 Boolean case is active
via python3 solvers/z18_k7_complete.py --k3 --seconds 360.


The alternative load-119 split selects a 10-by-11 or 11-by-11
K3,3-free corner of weight at least 60. The 9-by-11 alternative is
excluded by both programs. Replay using:

```bash
python3 verifiers/z18_load119_corner.py --profiles 9 >build/load119-corner9.in
g++ -O3 -march=native -std=c++20 -DCORNER_WIDTH=11 verifiers/z18_corner_profiles.cpp -o build/check_z18_corner_11
build/check_z18_corner_11 9 <build/load119-corner9.in
python3 verifiers/z18_load119_check9.py <build/load119-corner9.in
```

Both searches now exclude any height-ten corner of weight at least 64
from a maximum-eight load-119 core. For the direct enumeration, generate
all 666 unfiltered profiles at weights 64 through 67. There is one
ordered weight-64 corner and none at higher weights. The transposed
intersection enumeration using the older 575-profile filter returns
five ordered corners. The current 377-profile filter is a subset of
that filter. For every resulting corner, any outside row has size at
most six, so the seven remaining rows cannot supply the required 45
marks. Replay the direct search and the current filtered cross-check:

```bash
python3 verifiers/z18_load119_corner.py --profiles 10 \
  | awk '{w=0; for(i=1;i<=10;++i) w+=$i; if(w>=64) print}' >build/load119-corner10-high.in
build/check_z18_corner_11 10 <build/load119-corner10-high.in >runs/z18/load119-corner10-high.tsv
python3 verifiers/z18_load119_corner.py --profiles 10 --local \
  | awk '{w=0; for(i=1;i<=10;++i) w+=$i; if(w<64) next; for(i=11;i<=21;++i) printf "%s ",$i; for(i=1;i<=10;++i) printf "%s ",$i; print 0}' >build/load119-corner10-transpose.in
build/check_z18_corner_11 11 --intersections <build/load119-corner10-transpose.in >runs/z18/load119-corner10-cross.tsv
python3 verifiers/z18_load119_finish_bound.py runs/z18/load119-corner10-high.tsv
python3 verifiers/z18_load119_finish_bound.py --transposed runs/z18/load119-corner10-cross.tsv
```

The height-eleven screen for the 693 filtered profiles of weight
70 through 73 is running. Generate its input via
`python3 verifiers/z18_load119_corner.py --profiles 11 --local`
and keep rows where the first eleven fields sum to at least 70.
The degree-12--degree-12 edge reduction gives a square 11-by-11
corner with every line of size three through seven and weight
at least 63. Generate its profiles with
`python3 verifiers/z18_load119_corner.py --profiles 11 --mutual --local`.
Keep one profile from each transposed pair. Both the direct
intersection and column-triple modes excluded all 129 such
profiles at weights 70 through 73.
At 69, two modes finished all 225 ordered profiles, finding the
same two corners. The row-size bound and the four-column
capacity search both exclude them. See [the proof](docs/z18.md#a-corner-at-an-edge-joining-two-degree-12-vertices).
The oriented search at 68 has 107 inputs. Generate them with
`--mutual --local --incidence --orient --weight 68`. The other
orientations are covered by transposing the entire candidate.
Both modes finished with the same 92 corners. Both core
completion checks rejected all 92. Weight 68 is closed.
Pass `--packed` to the corner enumerator to propagate the
allowed rows as bitsets. On the first 120 weight-69 profiles,
it matched the column-triple mode and cut CPU time from 4.47
to 0.52 seconds.

For weight 67, the [degree-group filter](docs/z18.md#screening-degree-profiles-by-incident-row-groups)
leaves 402 ordered profiles and 211 after choosing one orientation.
Generate the input with
`python3 verifiers/z18_load119_corner.py --profiles 11 --mutual --local --incidence --orient --weight 67`.
The packed and column-triple searches matched all 211 profiles
and all 3,711 corners. Both
completion checks found 20 cores, six with a size-twelve
support, and neither could pack enough outside columns.
For a direct replay build `build/check_z18_load119_wing_finish`
from the updated verifier, add `--list-cores`, and pipe its
standard output to `python3 verifiers/z18_load119_core_pack.py`.
The same oriented generator produced 343 profiles at weight 66.
Both completion checks agreed on all 334,037 corners from the
packed search, including 18,454 raw cores and 5,848 with a
size-twelve support. No core packed enough outside columns.
The column-triple replay matched all 343 weight-66 profiles
and all 334,037 ordered corners.
Use the [replay commands and digests](docs/z18.md#screening-degree-profiles-by-incident-row-groups).
The four-column checker propagates a bitset when a quadruple
reaches capacity. On 2,001 weight-66 corners it matched the
previous nodes and two cores exactly, using 2.06 CPU seconds
instead of 13.82.


The wing-first enumeration excludes weight 63 on all 153
ordered wings (14 up to relabelling). The independent row
strip search is still running. At weight 64, there are 499
wing representatives. Exhaustive enumeration gave 195 strips
and 172 corner row lists. Both raw-core completion programs
exclude all 172. To reproduce the branch:

```bash
g++ -O3 -march=native -std=c++20 solvers/z18_load119_wing.cpp -o build/z18_load119_wing
g++ -O3 -march=native -std=c++20 verifiers/z18_load119_wing_finish.cpp -o build/check_z18_load119_wing_finish
python3 verifiers/z18_load119_wings.py 44 --distinct >build/edge64-wings.in
build/z18_load119_wing --list <build/edge64-wings.in >runs/z18/edge64-strips.tsv
python3 verifiers/z18_load119_extract_corners.py <runs/z18/edge64-strips.tsv >build/edge64-corners.in
build/z18_119_d4 8 1 0 1 --corner 11 <build/edge64-corners.in
build/check_z18_load119_wing_finish <build/edge64-corners.in
```

For weight 63 use wing weight 45 and expect an empty strip list.
For weight 65, generate the 9,424 representatives of wing
weight 43 and check them in blocks of at most 64.

```bash
python3 verifiers/z18_load119_wings.py 43 --distinct >build/edge65-wings-complete.tsv
(ulimit -t 360 -v 2000000 -f 32768; bash experiments/run_z18_wing_shards.sh 0 256)
```

The shard script checks the wing table against its SHA-256 digest.
Read [the completed ranges](experiments/z18/edge65-ranges.tsv)
and choose an uncovered interval. A receipt includes strip count
and the number of distinct corner row lists after stripping the wing.
If a corner survives the raw-core check, the shard script enumerates
its extensions and runs both packing checks before writing a
receipt. Build `build/z18_119_d4` and `build/check_z18_119_d4_B`
for this step. The [first surviving raw cores](experiments/z18/load119-edge65-9152-9216-cores.tsv)
were the three extensions of one corner in [9152,9216).
Both packing checks rejected all three. The completed
table now covers all 9,424 wings. It gives 1,931 strips,
1,379 distinct corner row lists and 19 raw cores across all
shards. Both packing checks reject all 19. Direct future work
toward weight 197 or a stronger obstruction at that weight.

The generator now caches row-choice orbits and separates columns
by their sizes and pairwise intersection counts before checking
permutations. The ordered output matched the previous generator
at wing weights 44 and 45, and the first 9,194 wings at weight 43
matched the older run before it stopped. A complete replay with
the earlier translation-table generator then matched all 9,424. At weight 44 CPU time
fell from 9.03 to 2.78 seconds on the EPYC. Two implementations
of the refined generator agreed on all 9,424 wings at weight 43,
which took 31.78 seconds with caching.

The strip solver also caches the compatibility filter for each
column of a fixed wing. On a weight-43 control covering wing
indices [2829,2850), search nodes matched and CPU time fell
from 26.03 to 21.70 seconds. A weight-44 control with 98 strips
gave byte-identical output and receipts.

The solver now also bounds the remaining weight using distinct
columns of size six and seven. These columns cannot repeat
because their intersection would exceed five. The same
weight-43 control fell from 21.70 to 3.25 CPU seconds, with the
same empty strip list. The weight-44 control still produced
the same 98 strips byte for byte.


Also test `--pair-five b` for mate sizes b from five to eight.
This branch requires intersection five with a selected row of size
eight and imposes the maximum mate size. The first 70 tasks of the
(8,8) branch each completed on the 421-task table. They found 72
valid cores, 18 with a size-twelve support, and zero packs.

An independent way to order the load-119 search is to select one
of the size-eleven columns and fix the row sizes of its 11
neighbours and six non-neighbours. The new mode
`--eleven-column 87777777776 777777 --min-eleven 2` has 664 tasks
and completed its first task with zero leaves. One control on
the all-seven profile also completed. For exactly one size-eight
row, the sole low row has size six. The other three profile
pairs are `87777777777 777776`, `77777777776 877777`, and
`77777777777 877776`. Task indices are local to the profile pair.
To restrict this verification to intersections at most five, use
`--eleven-column-small-pairs` in place of `--eleven-column`.

1. **Certified: $196 \le z(18,18;4,4) \le 198$** (`verifiers/z18_199.py` + `verifiers/z18_198.py`).
   Additionally, for any $E \ge 197$, $P(11) \le 110$ and $P(12) \le 119$
   (all $17\times12$ weight-120 regular cores for $q=1..9$ independently
   excluded by `solvers/z18_twelve_mt.cpp` and `verifiers/z18_twelve_mt.cpp`).
   For any hypothetical $E = 198$ square, $P(10)=103, P(11)=110, P(12)=119$
   everywhere and both sides have degree sequence $[10^k, 11^{18-2k}, 12^k]$
   with $k \in \{0, 3, 4, 5, 6, 7\}$.
   For k=7, replay python3 verifiers/z18_k7_middle.py. The four
   degree-11 rows and columns have only four possible middle blocks.
   The incident strips reduce to at most 20,512 partial matrices.
   A Boolean completion search of middle-block indices 0 and 2
   is active. To resume or refine, run
   python3 solvers/z18_k7_complete.py --core 0 --seconds 300
   --output runs/z18/k7-198.txt (one process, CPU cap 680 seconds,
   2,200,000 KiB memory). Use core indices 0 through 3. Optional
   --strip fixes a deterministic mixed-radix index, 0 through 255
   for the first two cores and 0 through 9999 for the last two.
   - **Degree-12 load-119 progress (Solver A complete for `first != 8`; Verifier B pending)**:
     - `first = 12, 11, 10, 9` (`solvers/z18_119_d4.cpp`, exact $d \ge 4$): EXCLUDED (0.32 s for 10–12; 1m12.7s / 1,473 cores for 9).
     - `first = 7` (all 17 rows size 7): EXCLUDED via $K_{3,3}$-free column decomposition (`solvers/z18_119_first7_pair6.cpp` 7.1 s; `solvers/z18_119_first7_col11.cpp` 16.8 s; `solvers/z18_119_first7_col10.cpp` 4m23.9s).
     - **Immediate next upper-bound steps**:
       1. Exclude **`first = 8`** for load-119 (`solvers/z18_119_d4.cpp` has 2,632 depth-4 tasks; tasks 0..500 with multiple 8s finish in ~1 min, while `(8,7,7,7)` tasks need the same $K_{3,3}$-free column-11/10 decomposition or pair-split to run in minutes instead of hours).
       2. Complete independent **Verifier B** (`verifiers/z18_119_first7_B.cpp` and `verifiers/z18_119_d4_B.cpp` — note in `Mode0` of `z18_119_first7_B.cpp` add `popAnd`/stronger pruning or check why `mode 0` ran >5 min vs 7.1 s in `split7`).
       3. Attack **$k = 0$ (11-regular $18\times18$ at $E = 198$)**: every $17\times11$ core has weight 110, all 11 columns of size 10, row sizes in $[4, 11]$ (average $6.47$), and must pack 7 outside columns of size 11 (`excess = 7`). Apply the same $K_{3,3}$-free column-10 decomposition (`10` rows with bit 10 = 1 form a $K_{3,3}$-free $10\times10$ matrix!).
2. **Metal GPU lower-bound solvers (all verified `PASS final recount`)**:
   - `solvers/z18_gpu4.metal`/`.mm` (~30.8M chain-steps/s, ~2.9B exact moves/s), `z18_gpu_pt` (parallel tempering), `z18_gpu_gls` (breakout/GLS): all unconstrained runs plateau at `best = 12` (197) and `best = 6` (196).
   - `solvers/z18_gpu_quot.metal`/`.mm`: solved `k4_bench 196` → `k44 = 0` in **0.54 s**; swept 22 symmetry groups at 197/198 (`z3_3_sym`, `z3_3`, `z2_2_sym`, `z2_4_sym`, `z2_6` hit `best = 12` at 197; `k4_a..d` 18–38; `s3_*` 18–42; `k4_bench 198` 24; `c6_0`/`z3_0` 18 at 198).
   - `solvers/z18_gpu_deg.metal`/`.mm` (exact degree-preserving 2×2-switch SA, ~19.4M steps/s): hit `best = 12` on `197_a` (`[10^1, 11^{17}]`, 32,768×262,144) and **`best = 17` on `reg11` (`[11^{18}]`, $W = 198$ — best weight-198 score so far)**.
   - **Immediate next lower-bound steps**:
     1. Test **Clingo / SAT (Kissat/CaDiCaL)** on small quotient spaces (`s3_*`, `c6_0`, `k4_bench 198`) and **LNS** (freeing 30–50 cells around `data/z18_196.txt` or `runs/z18/gq_k4_bench_196.txt`).
     2. Test **non-isomorphic / asymmetric quotient spaces** (e.g. $C_2$ with asymmetric row/col actions, $D_4$, $C_4$, or $K_4$ with 1-orbit/3-orbit variations allowing odd weight 197) and **combined 2×2-switch + quotient** on GPU.
3. Seven deletions confirmed. Both passes completed without leaves for
   C3 (9,3), (6,3) and now (6,6) in z18_B_partial. Other actions remain.
4. Historical logs: Flex through 11061 best 12, Guided through 11066 best 25, Symmetric through 11072 best 14. Check candidates with both verifiers (`build/check_z18_4` and `verifiers/z18_4.py`). Fetch before pushing `origin work`.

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

### Mac load-103 checkpoint

For the depth-four canonical range 149..844 skip only task IDs recorded
at depth four in experiments/z18/load103-mac.tsv, plus indices absent
from the canonical task map. For each task i save stdout as i.out and
stderr as i.err. Run z18_complete_ten with 3000000 nodes per core and
save its stdout as i.result. Inspect any witness or unknown before
running python3 experiments/z18_mac_receipts.py runs/z18/mac103.
The depth-five rows in the table are raw tasks for depth-four task 148.

Depth-five raw load-110 receipts are in experiments/z18/load110-depth5-mac.tsv.
Skip recorded zero-survivor tasks. Complete any positive packs separately.

The updated z18_complete_ten replaces mask scans with direct generation.
Task 527 passed both versions. Rebuild with -DCORE_WIDTH=11 for load 110.

Latest Mac checkpoint — Load 103 through 398 completed tasks with 26437 cores rejected.

Latest Mac checkpoint — Width eleven triple masks matched tasks 139 and 140 in 57.02 vs 65.59 CPU seconds.

Latest Mac checkpoint — 54 depth-five load-110 tasks finished without packing survivors.
Partial load-103 tasks 653 and 655 each have 12000 rejected prefix cores. Do not skip either whole task without a full receipt.
