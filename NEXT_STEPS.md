# Resuming the campaign

Start with `git status -sb`, `make test` and [RESULTS.md](RESULTS.md). All cited data are committed. Large working files in runs/ and the literature scratch directory .cache/ are optional. User authorized pushing each commit to origin work. Do not post to any other service.

1. The complete 15-colour range and order-181 replay pass `make verify15`. See [the draft](paper/cyclic15.pdf). Repeat the independent circular-distance search with `make crosscheck181`. Reproduce quotient searches from experiments/cyclic15.jsonl.
2. Continue modular k = 16. Use pairs under reflection and a centre-deleted row for odd orders, and smaller translation quotients for multiples of 4. Upper obstruction 209 from Gordon. See runs/next for 12-mark libraries. Allow a longer quotient by sampling several leading rows.
3. Pursue H(9,12) at n = 109–114 by cost-ordered exhaustive packing and interval SR(12) using sign choices on reflection pairs. Read the source comparisons before selecting parameters. Finish the bounded parallel runner and provenance registry.

Use one thread per search with at most four concurrent workers and explicit limits such as `ulimit -t 1800 -v 5000000 -f 65536` in a Bash subshell. Never infer nonexistence from a quotient search.
