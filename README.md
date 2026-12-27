# Karp Lab · finite optimization

The modular Sidon–Ramsey number $M(k)$ is the first positive order at
which a cyclic group cannot be partitioned into at most $k$ Sidon sets.

- **$M(15) = 181$.** The [two-page draft](paper/cyclic15.pdf) explains
  the proof. We supply [the colourings](records/cyclic15.tsv) and
  [two independent searches at 181](docs/obstruction.md).
- **$M(16)$ is either 207 or 209.** The [certificates](records/cyclic16.tsv)
  cover every order through 206 and also 208. The [published upper
  bound](RESULTS.md#sixteen-cyclic-colours--27-december-2026) leaves
  only order 207 to decide.

## Reproduce the results

Use GNU C++20 and Python 3.12 from the repository root. Lean is optional.

| Command | What it checks |
|---|---|
| `make test` | Published benchmarks and regression tests |
| `make verify15` | All orders through 180 and the minimum-third search at 181 |
| `make crosscheck181` | A second enumeration by circular distances |
| `make verify16` | Every saved sixteen-colour certificate |
| `make lean` | The positive results and the counting argument in Lean 4.24.0 |

The [Lean notes](lean/README.md) explain the external size bounds
at 181 and 209. The positive certificates can be checked without the solvers.

## Research notes

- [Results and provenance](RESULTS.md)
- [Research journal](JOURNAL.md) and [restart guide](NEXT_STEPS.md)
- [Twenty candidates and ranked research plan](RESEARCH.md)
- [Source audit](research/SOURCES.md) and [working conventions](AGENTS.md)

Research in progress. No leaderboard or paper submissions.
