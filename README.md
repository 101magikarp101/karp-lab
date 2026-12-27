# Karp Lab · finite optimization

**The first cyclic group needing more than 15 Sidon colours has order 181.** Run `make verify15` to check the entire range and replay the obstruction. [Two-page draft](paper/cyclic15.pdf) · [Certificates](records/cyclic15.tsv) · [Proof and sources](RESULTS.md)

For sixteen colours the verified range reaches **202**. Order 208 also has a certificate. Run
`make verify16` or see the [construction notes](docs/cyclic16.md).
The independent check of the obstruction at 181 runs with
`make crosscheck181`.

- [Twenty candidates and ranked research plan](RESEARCH.md)
- [Source audit](research/SOURCES.md)
- [Research journal](JOURNAL.md)
- [Working conventions](AGENTS.md)

Research in progress. No leaderboard or paper submissions.

[Verified results and commands](RESULTS.md) · [Restart guide](NEXT_STEPS.md)

Run `make test` with GNU C++20 and Python 3.12. The solver is separate from the two independent certificate checkers.

With Lean 4.24.0, `make lean` checks the constructions and the counting
argument. The [Lean notes](lean/README.md) explain which upper bound
remains external.
