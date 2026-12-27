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
classes of size 13 and one of size 12. Regenerate the affine library with
`build/modular 207 13 0 > build/207.txt`. The 493 bases are a starting
point for search. See the [sampler and commands](docs/cyclic16.md#the-remaining-order-207)
and [completed batches](experiments/reflect207.jsonl). Seeds 1607–1609
also appear in the [journal](JOURNAL.md). To reuse the first two pairs
across trials, pass a batch size of 512 after the seed and trial count.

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
