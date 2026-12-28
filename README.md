# Karp Lab · finite optimization

The modular Sidon–Ramsey number $M(k)$ is the first positive order at
which a cyclic group cannot be partitioned into at most $k$ Sidon sets.

- **$M(15) = 181$.** The [two-page draft](paper/cyclic15.pdf) explains
  the proof. We supply [the colourings](records/cyclic15.tsv) and
  [two independent searches at 181](docs/obstruction.md). Lean also
  checks the [full theorem](lean/Bound181.lean).
- **$M(16) = 209$.** The [certificates](records/cyclic16.tsv) cover every
  order from 181 through 208 (extending the earlier orders through 180).
  Two independent exhaustive searches at
  [209](docs/obstruction.md#fourteen-marks-at-207-and-209) rule out a
  14-mark Sidon set, and Lean checks the [full theorem](lean/Bound209.lean).
  The [two-page draft](paper/cyclic16.pdf) summarises the proof.

## Reproduce the results

For order-207 experiments, `make library207` restores the 493 affine
bases in the original search order. To regenerate independently of
the stored rows see [the restart guide](NEXT_STEPS.md#restart-from-a-clean-checkout).

Use GNU C++20 and Python 3.12 from the repository root. Lean is optional.

| Command | What it checks |
|---|---|
| `make test` | Published benchmarks and regression tests |
| `make verify15` | All orders through 180 and the minimum-third search at 181 |
| `make crosscheck181` | A second enumeration by circular distances at 181 |
| `make crosschecklibrary207` | Independent enumeration of all 493 affine classes at 207 |
| `make verify16` | Every saved sixteen-colour certificate through order 208 |
| `make crosscheck209` | Circular-distance exclusion of 14 marks at 209 (and `crosscheck207` at 207) |
| `make lean` | All positive colourings through 208 and the counting argument in Lean 4.24.0 |
| `make lean-search` | Search completeness, affine symmetry reduction and small controls |
| `make lean181` | All four finite cases and the full proof of $M(15)=181$ |
| `make lean209` | All four finite cases at 209 and the full proof of $M(16)=209$ |

The [Lean notes](lean/README.md) explain the proof and its reliance on
the Lean compiler for finite evaluation. The positive certificates can
be checked without the solvers.

## Active search

**196 ≤ z(18,18;4,4) ≤ 197.** [Proof and reproduction](docs/z18.md#excluding-weight-198) · [Earlier paper](paper/z18.pdf) · [Research log](queue/z18.md)

## Research notes

- [Results and provenance](RESULTS.md)
- [Research journal](JOURNAL.md) and [restart guide](NEXT_STEPS.md)
- [Twenty candidates and ranked research plan](RESEARCH.md)
- [Source audit](research/SOURCES.md) and [working conventions](AGENTS.md)

Research in progress. No leaderboard or paper submissions.
