# Status & Reproduction Guide

Start with `git status -sb`, `make test`, and [RESULTS.md](RESULTS.md).
The directories `runs/`, `build/`, and `.cache/` are gitignored scratch space.
The user authorized pushes to `origin work` only.

## STOPPED 2 January 2027: z(18;4), at the user's request

On Leaps in Bounds z(18;4) = 196 is exact. The upper bound 196 is **attested**, by us
([#1309](https://github.com/daniel-munro/leaps-in-bounds/pull/1309), merged, Lean 4.24 with `native_decide`, so it trusts
the Lean compiler and, through compiled plugins, the C toolchain). Best **verified** upper bound: 200
([#1294](https://github.com/daniel-munro/leaps-in-bounds/pull/1294), merged). Nobody independent has run the 196 proof.

**Do not finish 198 or 197 for Leaps.** `scripts/check_certificates.py` compares a new certificate with the strongest
existing one, attested or not, and fails a weaker one. So 198 would be refused as weaker than the attested 196.
Only a kernel proof of 196 itself could upgrade it. Check this rule before working on any bound that is already attested.

**Kernel proof of 198: NOT proved, no known obstacle left.** State on Lean 4.37.1, all committed:

- Proved: the sharper core check, the caps (`Karp.capped199`, standard axioms), the width-10 search (`RunsB0`), and 3 of
  the 24 width-11 modules (`RunsA0` to `RunsA2`). `RunsA3` to `RunsA23` and `Main198` have not been run. No replay yet.
- Time so far: 58, 130 and 143 s of CPU for the three modules, up to 7.9 GB. All 24 should take about 45 min of CPU
  (extrapolated). Wall time was up to 8 times longer because other jobs used the machine.
- To resume: make the native files and `build/k198/prune/unused.txt` if `build/` is gone (README of
  `experiments/z18/kernel-198`), then `UNUSED=... SKIP_REPLAY=1 lean/leaps/kernel/package.sh Main198 upper198 1`, then
  without `SKIP_REPLAY` for the replay. Package: 464 kB with unused declarations left out (limit 500 kB).
- A pull request needs the user's permission.

197 needs three more claims (same README), two without a practical method. The old lemma `subs_card` by evaluation and the
tree builder are much slower on 4.37.1 than on 4.36.0.

`Main200` has not been rebuilt since `Ten`, `Eleven` and `Core` changed and `env.sh` and `package.sh` moved to 4.37.1.
The merged 200 proof is unaffected: its files are in the Leaps repository, and commit 4857989 here still has the old ones.

## Kernel proof of z(18;4) ≤ 200 done, next 199 (1 January 2027)

**Status: `Karp.upper200 : UpperBound 18 4 200` is proved on Lean 4.36.0 with
only `propext`, `Classical.choice` and `Quot.sound`.** The verified bound on
Leaps in Bounds (1 January) is 204. Submitted with the user's permission as
[daniel-munro/leaps-in-bounds#1294](https://github.com/daniel-munro/leaps-in-bounds/pull/1294)
from the fork 101magikarp101/leaps-in-bounds (local checkout `.cache/leaps-pr`).
Any further pull request needs permission again. 199, 198, 197 and 196 have no kernel
proof.

Files: [lean/leaps/kernel](lean/leaps/kernel), final theorem in
[Main200.lean](lean/leaps/kernel/Main200.lean). Method and counts:
[kernel-200](experiments/z18/kernel-200/README.md). To build the package and
run the upstream checker, run `bash lean/leaps/kernel/package.sh`. It needs the
cached Leaps checkout in `.cache/` and writes only to `build/package`.
Result of one run on this Mac: accepted, 112 s for the replay, 5.0 GB peak memory,
28 modules and 240 kB of source (the limit is 500 kB). Their full check
(`verify_certificates.py --dry-run`, sandboxed build and replay) took 303 s. The
certificate file is
[here](submissions/leaps-in-bounds/z18-upper-200/zarankiewicz-18-4-upper-200.yml).

### Next: 199 (exclude weight 200)

Needs no 11@111 (line degree ≤ 14) and no 10@107 (done). The weights are in
`weights-200.json`, checked exactly by `check_weights.py`. Everything in Lean is
reusable: new tree and fronts at 111, new weight table, `leaf` with W = 200.

- Size from a native copy of the kernel search (`mirror.cpp`): 4,537 fronts,
  about 4.6e7 steps (sample of 113 fronts gave 4.9e7), 638,700 cores. The 112
  search has 91,590 steps and the kernel needs about 0.2 ms a step and 10 ms a
  core. At that rate 199 takes about 4.5 h on this Mac. Aim for 5 times faster.
- The leaf rule allows only 4 picks at W = 200. Some cores need more, so the
  rule has to be stronger (try more intersections, or a second choice).
- Applying the outside rule to partial cores (`mirror.cpp`, PK=4) removes 93%
  of the complete cores but under 1% of the steps. Use it for the last three rows.
- About 65% of steps lead to an empty candidate list. Testing for that before
  the recursive call is the first thing to try.
- Split the search into many theorems: memory is freed between declarations.
- Alternatives found by the linear program for 199: 11@112 with 10@105, or
  11@112 with 10@106 and 12@121. Both need larger searches (10@105 about 1.5e8
  steps, 12@121 and 12@122 did not finish in 55 s natively).

### Below 199

The obstruction becomes near-regular. At weight 198 every line can have degree
11 and load 121, so no excluded core heavier than 11@110 helps. Ideas: exclude
11@110 only with nearly equal column sums, and use that every line must be tight.
Counting alone cannot do it: 11@112 exists, so the slack in
sum c(c-1) <= sum z(17,d;3,4) at (11^17, 10) is at least 48.

### Kernel facts worth keeping

- `Nat.log2` is not accelerated (23 ms at 5,000 bits). Find bits with
  `S xor (S - 2^B)` modulo a small prime and a lookup table.
- Only the low 64 bits of a literal are hashed. Every family of large numbers
  needs varied low bits, or the cache becomes a long list (75 ms per core
  instead of 10).

## Earlier notes on 196 (before the cheaper reduction, 1 January 2027)

**Status: there is no kernel proof of 196 yet, and no design is known to fit
the time limit.** What exists is the native Lean proof (attested only).

Goal: `UpperBound 18 4 196` on Lean 4.36.0 using only `propext`,
`Classical.choice` and `Quot.sound`. The Leaps job stops at 350 minutes and
replays in one process on a GitHub runner, so aim for about 3 h on this Mac.

Paused at the user's request with everything pushed to `origin work`. No runs
are in progress. Two choices were open: build 198 first (recommended, see
Fallback), or keep looking for a way to shrink 196.

To resume: read this section, run `bash lean/leaps/outside/check.sh` (needs the
cached Leaps checkout in `.cache/`), then see the
[script index](experiments/z18/kernel-sizing/README.md).

### What is proved

[Finish196.lean](lean/leaps/exact/Finish196.lean) reduces 196 to two claims at
weight 197: `LoadCap 10 112` (no core 10@103 or heavier) and `LoadCap 11 120`
(no core 11@110 or heavier). Width 9 is done. Notation: k@w is the 17×k matrix
of the other rows on the k columns of a line, with w ones and no 3×4 block.
Both claims are open in the kernel. About 3.6e8 classes of 11@110 (estimate)
and 5e6 of 10@103 must be excluded.

### Current direction

1. **Exclusion is now cheap.** Fix a core. Each outside column is a row set y.
   A set q of four rows lying in m(q) core columns lies in at most 3-m(q)
   outside columns. The linear program over all y then bounds the outside
   weight. It excluded every sampled core (18 per type, widths 10-12, several
   weights), usually by 2-4 marks. See `config_lp.py`.
2. **Certificates are small.** Weights on 6-50 four-row sets suffice
   (`lp_dual.py`). Check: |y| ≤ mu + sum of weights inside y for every y, and
   the total stays below the needed weight (`outside_lt` in
   [Cover.lean](lean/leaps/outside/Cover.lean)).
   An unweighted form is simpler: list the four-row sets Z that no outside
   column may contain and a few F that at most one may contain, and check that
   no s rows meet all of them. [Hit.lean](lean/leaps/outside/Hit.lean) proves
   this check sound (`outside_le`, standard axioms only). Run
   `bash lean/leaps/outside/check.sh`.
   [Link.lean](lean/leaps/outside/Link.lean) (`exclude`) derives the hypotheses
   from "no four rows share four columns", for a core given by its rows.
   Missing: connecting that form to `Free M` in Base196.lean.
   Coverage in samples (`hit.cpp`): at 198, 120 of 120 cores 11@111 and 149
   of 150 cores 10@104. At 196, only 65 of 150 cores 11@110 and 85 of 150
   cores 10@103, so 196 also needs the weighted form.
   Speed: [Bench.lean](lean/leaps/outside/Bench.lean) excludes 100 sampled
   cores 11@111 at weight 199 from end to end, 1.5 s of kernel time, 15 ms per
   core. The hitting check alone is 2.5 ms. The rest is row overlaps, lookups
   and weight sums, which a search engine would mostly already have.
3. **Listing the cores is the bottleneck.** Start from the 8,176 classes of
   eight 7-sets on 11 points (`sev.cpp`), then add nine 6-sets. Per class:
   about 59 candidates, 1.1e6 partial sets, 41,000 complete cores, 19 ms of
   native C++ (`tcount.cpp`). The kernel needs about 1 s per class.

### Try next, in order

1. Build the counting step for one real class: fix 3 rows, AND precomputed
   masks over the list of compatible 6-row sets (about 333,000 of them).
   A synthetic loop (`mask_loop.lean`) ran 26,700 steps of five 50,000-bit
   ANDs in 1.4 s in the kernel, about 50 microseconds each. At 13,350 steps
   per class that is about 0.7 s, or 1.5 h for all classes. Table lookups and
   building the 6-row lists are not included, so the real cost is higher.
2. Avoid extracting solutions one at a time. Idea: supply the list as a
   generated hint, check each entry, and compare its length with the popcount.
   Hints for all classes are several GB, which may be too much. Excluding all
   41,000 cores per class is a further 0.8 s per class by hand count, and the
   weights would have to be found during the build. This is the open gap.
3. Find a much cheaper exclusion test per core, or a way to avoid treating
   cores one by one. Shared certificates do not work (see dead ends).
4. Only then write the Lean engine and its soundness proof.

### Useful extra: zero-sum scores

Scores of the 36 lines sum to zero, so only cores with score ≥ 0 matter: about
2e7 instead of 4e8 (`split.cpp`, `fit_loop.py`, `identity.py`). Catch: lighter
cores (11@109, 10@102, 12@118) then also need listing, and there are far more
of them. No cheap way to list them is known.

### Dead ends (measured, do not repeat)

- Dense square subgrids (10 to 15 lines a side): 2e9 or more classes each (`cnt.cpp`).
- Column-by-column listing: peaks at 1e8 to 1e11 classes even when almost all
  column overlaps must be 6 or 7 (`colk.cpp`).
- Score pruning inside the row search: it only acts on the last row (`tb.cpp`).
- The linear program on partial cores: too weak until all 17 rows are known
  (`slp.py`). With 8 of 18 full columns it still allows about 199 (`jlp.py`).
- The linear program with row caps added (each row in at most 11 columns):
  still no exclusion with 9 to 12 of 17 rows known (`slr.py`).
- One certificate for many cores: on one class of 8,736 cores, a certificate
  excludes 3 to 9 cores. Designed for a family of near neighbours it excludes
  at most 12 (`lam.py`, `share.cpp`, `robust.py`). Hundreds are needed.
- Weights given by a fixed formula: 77-86 where under 76 is needed (`canon.py`).
- Scores adapted to the degree profile, or including single outside columns:
  no useful reduction.
- Also see the kernel-sizing entries in [JOURNAL.md](JOURNAL.md).

### Fallback: 198, which looks feasible

z(18;4) ≤ 198 needs only 11@111 (about 2e5 classes) and 10@104 (about 3e3)
at weight 199. It would improve the verified 204 and share the same engine.
For the main row pattern (nine 7-sets, eight 6-sets), 205 sampled classes give
3.5 choices of ninth row, then 7,800 partial sets and 62 complete cores each
(`t111.cpp`). Counting each family once, that is about 2.5e7 partial sets.
At the 180 microseconds per step measured for the scalar engine in
`lean/leaps/z200`, this is about 1.3 h. Not included: other row patterns,
10@104, generating the families, and the remaining proofs. Excluding 2e5 cores
at the current 15 ms each adds about 0.8 h.

Order of work for 198:

1. Lean search over one family of seven-rows, with a soundness proof. Time it.
2. Generate all families in the kernel and prove the list is complete.
3. Cover the other row patterns of 11@111 and all of 10@104.
4. Find certificates during the build with a greedy search like `hit.cpp`.
5. Connect `exclude` to `Free M`, and redo the load reduction at weight 199.
6. Replay, audit axioms, package. Submitting needs the user's permission.

All counts are sampling estimates and the linear programs use floating point.
None of this is a proof.

## Full 196 certificate · 1 January 2027 UTC

[Attestation draft](submissions/leaps-in-bounds/zarankiewicz-18-4-upper-196.yml)
now links to proof commit 289869e. Karp Lab is private. No publication
authorized. The [audit](lean/leaps/full/README.md) passed on the existing
build. The lower bound and the list-to-Finset equivalence replay in the
kernel. The full upper proof still uses native evaluation. A verified
upper certificate requires eliminating compiler trust from the search.
The original local build manifest predates dynamic shard generation.
Keep the existing objects for audits and use a separate clean directory
for a fresh full run.

## Kernel submission candidates · z(9;4) ≤ 61 and z(11;5) ≤ 98

[Three-file package](submissions/leaps-in-bounds/kernel/) ready for review.
`bash lean/leaps/checkOdd.sh` compiled, checked the trusted statement and replayed
the kernel proof with Lean 4.36.0. Upstream main at 8d44f66 has verified 61 and 98
only on the lower side. No PR opened. Obtain authorization before publishing.

## Kernel verification for Leaps in Bounds

The exact 196 build below uses compiler trust. For kernel replay on Lean 4.36.0,
[the 202 draft](lean/leaps/ZarankiewiczUpper18_202.lean) now checks through
canonicalization and proves the conditional final reduction from 15×10 ≤ 94
and 15×11 ≤ 100 (K₃,₄-free). Both axiom audits show only the three standard
axioms. This is **not** an unconditional 202 proof. The remaining task is to
prove the DFS preserves a canonical counterexample through filtering,
branching, top frontier generation and shard reconstruction, then discharge
the seeds. The cached upstream project is at 2d1336cc5395b9bae111549593c8ea8be494b4b0.
Use its formal/ Lean environment with the trusted Zarankiewicz statement.

The 152 shard and three frontier equations passed locally in 337 s. To
repeat, in Karp Lab remove the final namespace closing line from the draft,
append the checked-in [witness fragment](lean/leaps/Seeds202.lean.inc),
then restore the closing line. Compile the combined file in the upstream
Lean environment. The fragment was extracted from the previous agent’s
packed data with the obsolete Boolean argument removed. No generator is
needed. Keep it separate from the small ready-to-submit package.


## Current status · 31 December 2026

### $z(18,18;4,4) = 196$ · Pure-Lean 4.24.0 proof COMPLETE

All 296 pure-Lean shard evaluations (`40/40` Width-10 + `256/256` Width-11), all soundness proofs (`Small`, `RectSound`, `PackSound`, `CanonSound`, `Fast10Sound`, `ExtendSound`, `ProjectedSound`, `PoolSound`, `ElevenSound`, `Bridge`, `Reduction`), and `Exact.olean` have built and passed cleanly on Lean 4.24.0 with zero `sorry`s and zero external C++/Metal/Python trust:

- **Theorems**: `Z18Eq196.exact196` and `Z18Eq196.upper_18_4_196` ([lean/z18/Exact.lean](lean/z18/Exact.lean)).
- **Axioms**: `[propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]`.
- **Full reproduction from scratch**: `bash lean/z18/verify.sh`
- **Leaps in Bounds submission**: Ready-to-submit attested Lean certificate and PR guide in [submissions/leaps-in-bounds/](submissions/leaps-in-bounds/).

### Earlier paused snapshot (historical)

**Paused (30 Dec, 19:50 CST) — ready to resume.** Do not claim full verification until `Exact.lean` builds.
- **Local `build/pure/` progress** (manifest-checked, preserved on disk for instant resume):
  - Shared modules (`Z18`, `Z18Eq196`, `Small`, `Rect*`, `Pack*`, `Canon*`, `Certified10`, `Fast10Sound`, `Bridge`, `Width9`, `Extend*`, `Eleven*`, `Projected*`, `Pruned`, `Pool*`, `Run10`, `Run11`, `NinePruned`, `Reduction`): **100% complete**.
  - **Width 10**: **40/40** shards (`build/pure/shards10/W10_*.olean`) + `Width10.olean` complete.
  - **Width 11**: **106/256 (41.4%)** shards complete (`Part7`: `51/128`, `Part8`: `55/128`); **150 shards remaining** (~3–3.5 h wall-clock on 10 cores).
- **Distributed parallel verification via GitHub (`origin work`)**:
  All 146 completed shards (`40/40` Width-10 + `106/256` Width-11) and `MANIFEST.sha256` are stored in `experiments/z18/pure-shards/` (`*.olean.gz`, ~8 KB each). Multiple conversations/machines can run disjoint slices in parallel with zero merge conflicts:
  ```bash
  # Worker w of N (0 <= w < N), auto-commits and pushes each completed shard:
  bash lean/z18/worker.sh <w> <N>
  # Once all 296 shards are in experiments/z18/pure-shards/:
  bash lean/z18/finalize.sh
  ```
- **Single-host resume command** (do not modify `.lean`/`.sh` files in `verify.sh`'s manifest before resuming, or `build/pure/inputs` will invalidate):
  ```bash
  bash lean/z18/verify.sh resume
  ```
  Note: make sure only ONE `verify.sh` process is running (check `ps` if resuming after an earlier session). Once all 256 Width-11 shards pass, `verify.sh` automatically builds `Verified.olean` and `Exact.olean` (`#print axioms Z18Eq196.exact196`). Then update `README.md`, `RESULTS.md`, `lean/README.md`, `docs/z18.md`, `JOURNAL.md`, and rebuild `paper/z18/z18-eq196.pdf`.
- The width-10 and width-11 proof obligations are 40 and 256 evaluations
respectively. Width 11 splits at six rows, using the reversed prefix.
The soundness theorem proves coverage for any positive shard count.

### Lean-only replay · 30 December evening

Use `bash lean/z18/replay.sh` for a fresh build through the width-10
shards. Lean 4.24.0 and its native compiler are the only proof tools.
No C++ search or saved survivor lists are needed. `Certified10.lean`
preserves the implementation covered by Fast10Sound. The local draft
Fast10 and Fast11 optimizations are not part of the proof. Width nine
and the width-ten soundness theorem compiled cleanly from source.
The 40 native shard evaluations are in progress. Width 11 first sizes
9, 10 and 11 passed. Sizes 7 and 8 remain open. Run `bash lean/z18/eleven.sh`
after replay.sh to check the reduction including NinePruned.
Older C++ restart instructions below are historical only.

### Lean update · 30 December afternoon

Run `make lean-z18`. Theorem `Z18Eq196.exactFromLarge` reduces the open
formal work to widths 9–11, with transposition and widths 0–8 proved.
The packing replays remain separate until coverage and encoding are proved.

### Paused 30 December CST · resume width-ten Lean certificates

All my jobs stopped. Rebuild on the next host with Lean 4.24.0 and C++20.
The compressed restart file contains 15,633 raw packing survivors from
5,193 of 5,196 canonical depth-five tasks. Each prefix count matched its
completed receipt. It is a checkpoint, not proof of coverage. Discard
all local partial and overlapping depth-six/nine outputs. Re-run the three
missing prefixes from scratch with raw depth-nine splitting as follows.

```bash
set -e
make lean-z18 lean-z18-pack
mkdir -p build/replay
c++ -O3 -std=c++20 -pthread -DSPLIT_D=9 verifiers/z18_anchor_B_mt.cpp -o build/replay/b9
gzip -dc experiments/z18/load103-lean-prefix.txt.gz >build/replay/all.rows
for pair in "11640 444 469" "11696 469 489" "11697 469 490"; do
  read -r id a b <<< "$pair"
  build/replay/b9 103 7 197 --min-column 7 --threads 10 --list-cores --receipts \
    --prefix-row 127 --prefix-row 399 --prefix-row 435 --prefix-row "$a" --prefix-row "$b" \
    >build/replay/$id.rows 2>build/replay/$id.log
  grep '^DONE VerifierB' build/replay/$id.log
  cat build/replay/$id.rows >>build/replay/all.rows
done
python3 verifiers/z18_reduce103.py build/replay/all.rows --write
```

Expected total 41,999. For an independent full restart compile without
`-DSPLIT_D=9` and run `103 7 197 --min-column 7 --threads 10 --list-cores --canonical --receipts`
without prefix flags. New prefix mode was smoke tested only. For bounded
memory split the 11640 prefix by its sixth mask (task map at depth six).
Mirror `lean/z18/Survivors.lean` with `runTen`, width 10, eight outside
columns, target 84 and the generated representative count. The parallel
2,088-image pilot was interrupted. Do not assume all pass. Python relabelling
and full enumeration coverage remain external. Check for concurrent edits
from the separate Book Ramsey campaign before staging files.

**Current priority — Lean certificates.** See [the subset proof](docs/z18.md#subset-caps).
Run `make lean-z18` with Lean 4.24.0. The reduction now compiles and proves
the matrix identities and deletion argument. `FiniteChecks` is still open.
Run `make lean-z18-pack` to verify the 57 width-eleven survivors from
their masks in Lean. The proof allows arbitrary column order. It does
not establish coverage of the input lists or the matrix-to-mask bridge.
The tightened caps apply to arbitrary selections, because completion
includes outside columns meeting the anchor. The resulting 36 > 26
slack contradiction supersedes the profile enumeration below. Verify
shared Metal negatives independently before claiming full independence.

- **$M(15) = 181$** — Complete & Lean-verified ([paper/cyclic/cyclic15.pdf](paper/cyclic/cyclic15.pdf)).
- **$M(16) = 209$** — Complete & Lean-verified ([paper/cyclic/cyclic16.pdf](paper/cyclic/cyclic16.pdf)).
- **$z(18,18;4,4) = 196$** — Computational result ([paper/z18/z18-eq196.pdf](paper/z18/z18-eq196.pdf)).
- **$R(B_5, B_{20})$ (Active, global bounds `46–50`)** — Independent `N=45` witness (`experiments/b5_20/n45_3c15_pass.txt`, `cost=0 PASS`); **`N=46` down to `cost=15`** (`experiments/b5_20/n46_3c15_cost15.txt`, `3×C15+1`: `deg=[15,17]`, `maxRedCN=5 (bad=15)`, `maxBlueCN=19 (bad=0)`).

### Resuming $R(B_5, B_{20})$ next session
1. **Immediate high-value target (`N=46` → `cost=0` sets a new lower bound $R(B_5, B_{20}) \ge 47$)**:
   - Warm-start **`9×C5+1` (`Z_5` symmetry, 207 orbit bits)** and **`15×C3+1` (`Z_3` symmetry)** Block-Tabu directly from `experiments/b5_20/n46_3c15_cost15.txt` (cost 15), plus conflict-guided unstructured Tabu (single + hinge + 2-switch) focused on the 15 bad red edges and their 2-hop neighborhood.
   - Port Orbit-Tabu / Orbit-SA (`solvers/b5_20_gpu_orbits.metal`) to the 14-core Metal GPU to search `9×C5+1`, `15×C3+1`, `3×C15+1` (and `N=47, 48, 49` abelian/multi-block layouts) at 100M+ orbit-evals/s.
2. **Current best snapshots** (all checked with `verifiers/b5_20_check.py`):
   - `N=45`: `experiments/b5_20/n45_3c15_pass.txt` (`3×C15`, **`cost=0 PASS`**)
   - `N=46`: `experiments/b5_20/n46_3c15_cost15.txt` (`3×C15+1`, **`cost=15`**, `badRed=15, badBlue=0`)
   - `N=48`: `experiments/b5_20/n48_3z2x8_cost120.txt` (`3×(Z_2×Z_8)`, `cost=120`, `badRed=88, badBlue=8`)
   - `N=49`: `experiments/b5_20/n49_3z4x4p1_cost224.txt` (`3×(Z_4×Z_4)+1`, `cost=224`, `badRed=144, badBlue=32`)
   - Exhaustive symmetric Cayley sweeps: `0` witnesses on $\mathbb{Z}_{46}, \mathbb{Z}_{47}, \mathbb{Z}_{48}, \mathbb{Z}_{49}, \mathbb{Z}_7^2$.

See [JOURNAL.md](JOURNAL.md) for the full chronological research log and [RESEARCH.md](RESEARCH.md) for other candidate problems if starting a new campaign.

## $z(18,18;4,4) = 196$ verification summary

Both **Solver A** (`solvers/z18_anchor_mt.cpp`, `solvers/z18_110_m7_pair6.cpp`, `solvers/z18_gpu_m7p5.mm`) and **independent Verifier B** (`verifiers/z18_anchor_B_mt.cpp`, `verifiers/z18_gpu_B.mm`) reported `P(10) ≤ 102` and `P(11) ≤ 109` at edge count `197`:

| Subcase | Solver A | Independent Verifier B | Result |
|---|---|---|---|
| `load 103`, max rows `8, 9, 10` | `experiments/z18/load103-at197.tsv` | `experiments/z18/load103-at197.tsv` | Excluded |
| `load 103`, max row `7` (`P(10) ≤ 102`) | `experiments/z18/load103-tail-mac.tsv` (`52,232/52,232` `empty`) | `experiments/z18/load103-verB-complete.txt` (`54,913,847` leaves, **`41,999/41,999` `complete10` `empty`**) | **Doubly excluded** |
| `load 110`, max rows `9, 10, 11` | `experiments/z18/load110-at197.tsv` | `experiments/z18/load110-at197.tsv` | Excluded |
| `load 110`, max row `8` (`minCol=8`) | `experiments/z18/load110-mc8-batch1.tsv`, `load110-mc8-batch2.tsv`, `load110-d6-complete.tsv` (sole survivor `4222` `empty`) | `experiments/z18/load110-max8-verB-complete.txt` (`407,611,446` leaves, sole survivor `4222` exact match, `empty`) | **Doubly excluded** |
| `load 110`, max row `7, pair ≥ 6` (`minCol=8`) | `experiments/z18/load110-m7-pair6.txt` (`272,609` leaves, `0` packed) | `experiments/z18/load110-m7-pair6-verB.txt` (`2,193,196` raw leaves, `0` packed) | **Doubly excluded** |
| `load 110`, max row `7, pair ≤ 5` (`minCol=8`) | `experiments/z18/load110-m7p5-d6-complete.tsv` (`1,730/1,730`, `1,573,635,266` leaves, `1,568,612,854` supports, `56/56` `empty`) | `experiments/z18/load110-m7p5-verB-complete.txt` & `.tsv` (`1,730/1,730`, **`1,573,635,266` leaves, `1,568,612,854` supports, `56/56` exact match, `empty`**) | **Doubly excluded (exact parity)** |

### Quick checks

```sh
# 1. Rebuild all LaTeX proof PDFs (incl. paper/z18-eq196.pdf)
make paper

# 2. Verify zero surviving degree-profile pairs at E=197 given P(10)<=102, P(11)<=109
python3 -c "
import sys; sys.path.insert(0, 'verifiers')
import z18_degree197 as z
z.CAP = (0, 17, 34, 51, 53, 61, 71, 81, 90, 96, 102, 109) + tuple(9*d+11 for d in range(12, 19))
z.COST = tuple(d*(d-14)+143-z.CAP[d] for d in range(19))
sys.argv = ['z18_degree197.py']; z.main()
"

# 3. Verify all M(15)=181 and M(16)=209 certificates
make test && make verify15 && make verify16
```

## Optional future follow-ups

- Pick the next target problem from [RESEARCH.md](RESEARCH.md).
- Update `docs/z18.md` if you want a longer narrative companion to `paper/z18-eq196.pdf`.
- External publication or pushing outside `origin work` requires explicit user permission per [AGENTS.md](AGENTS.md).
