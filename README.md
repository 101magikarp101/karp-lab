# Karp Lab · finite optimization

The modular Sidon–Ramsey number $M(k)$ is the first positive order at
which a cyclic group cannot be partitioned into at most $k$ Sidon sets.

- **$M(15) = 181$.** The [two-page draft](paper/cyclic15.pdf) explains
  the proof. We supply [the colourings](records/cyclic15.tsv) and
  [two independent searches at 181](docs/obstruction.md).
- **Sixteen colours suffice through 202**, and also at 204, 205, 206
  and 208. See the [certificates](records/cyclic16.tsv) and
  [construction notes](docs/cyclic16.md).

## Reproduce the results

Use GNU C++20 and Python 3.12 from the repository root. Lean is optional.

| Command | What it checks |
|---|---|
| `make test` | Published benchmarks and regression tests |
| `make verify15` | All orders through 180 and the minimum-third search at 181 |
| `make crosscheck181` | A second enumeration by circular distances |
| `make verify16` | Every saved sixteen-colour certificate |
| `make lean` | The positive results and the counting argument in Lean 4.24.0 |

The [Lean notes](lean/README.md) explain the external size hypothesis
at 181. The positive certificates can be checked without the solvers.

## Research notes

- [Results and provenance](RESULTS.md)
- [Research journal](JOURNAL.md) and [restart guide](NEXT_STEPS.md)
- [Twenty candidates and ranked research plan](RESEARCH.md)
- [Source audit](research/SOURCES.md) and [working conventions](AGENTS.md)

Research in progress. No leaderboard or paper submissions.
