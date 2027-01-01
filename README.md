# Karp Lab · Finite Optimization

Verified exact values established in this repository:

| Problem | Exact value | Proof PDF | Verification |
|---|---|---|---|
| Modular Sidon–Ramsey $M(15)$ | **$181$** | [cyclic15.pdf](paper/cyclic/cyclic15.pdf) | [Certificates](records/cyclic15.tsv), [two searches at 181](docs/obstruction.md), [Lean theorem](lean/cyclic/Bound181.lean) |
| Modular Sidon–Ramsey $M(16)$ | **$209$** | [cyclic16.pdf](paper/cyclic/cyclic16.pdf) | [Certificates](records/cyclic16.tsv), [two searches at 209](docs/obstruction.md#fourteen-marks-at-207-and-209), [Lean theorem](lean/cyclic/Bound209.lean) |
| Balanced Zarankiewicz $z(18,18;4,4)$ | **$196$** | [z18-eq196.pdf](paper/z18/z18-eq196.pdf) | [196-one matrix](problems/benchmarks/z18_4_196.txt), [pure-Lean proof](lean/z18/Exact.lean), [search receipts](experiments/z18/) |

## Quick reproduction

Use GNU/Apple C++20 and Python 3.12 from the repository root. Lean 4.24.0 and `pdflatex` are optional.

| Command | What it checks |
|---|---|
| `make test` | Published benchmarks and unit/regression tests |
| `make verify15` | Cyclic colourings through 180 and minimum-third exclusion at 181 |
| `make crosscheck181` | Independent circular-distance exclusion at 181 |
| `make verify16` | All saved 16-colour certificates through order 208 |
| `make crosscheck209` | Circular-distance exclusion of 14 marks at 209 (`crosscheck207` at 207) |
| `make crosschecklibrary207` | Independent enumeration of all 493 affine classes at 207 |
| `make lean` / `make lean-search` | Counting arguments, search completeness, and symmetry checks in Lean |
| `make lean181` / `make lean209` | Full Lean proofs of $M(15)=181$ and $M(16)=209$ |
| `bash lean/z18/verify.sh` | Full pure-Lean 4.24.0 proof of $z(18,18;4,4)=196$ (`Exact.lean`, 296 shards) |
| `make paper` | Rebuild all PDFs in `paper/` |

For $z(18,18;4,4)=196$, see [z18-eq196.pdf](paper/z18/z18-eq196.pdf), [lean/z18/Exact.lean](lean/z18/Exact.lean) (`Z18Eq196.exact196`, `Z18Eq196.upper_18_4_196`), and [RESULTS.md](RESULTS.md#balanced-zarankiewicz-z181844--196--31-december-2026).

## Repository map

- **[RESULTS.md](RESULTS.md)** — Headline results, provenance, and verification commands.
- **[NEXT_STEPS.md](NEXT_STEPS.md)** — Current status and reproduction notes (all active campaigns complete).
- **[JOURNAL.md](JOURNAL.md)** — Full chronological research log.
- **[paper/](paper/)** — Self-contained LaTeX proof PDFs organized by problem (`paper/cyclic/`, `paper/z18/`).
- **[lean/](lean/)** — Lean 4.24.0 formalizations organized by problem (`lean/cyclic/`, `lean/z18/`; see [lean/README.md](lean/README.md)).
- **[docs/](docs/)** — Detailed mathematical notes (`z18.md`, `obstruction.md`, `cyclic16.md`).
- **[solvers/](solvers/) & [verifiers/](verifiers/)** — Primary solvers and independent verifiers.
- **[experiments/](experiments/) & [records/](records/)** — Minimal certificates and verification receipts.
- **[RESEARCH.md](RESEARCH.md)**, **[research/SOURCES.md](research/SOURCES.md)**, **[AGENTS.md](AGENTS.md)** — Candidate backlog, source audit, and research conventions.

Local research only. No external leaderboard or paper submissions.
