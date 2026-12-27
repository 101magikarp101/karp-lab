# Resuming the campaign

Start with `git status -sb`, `make test` and [RESULTS.md](RESULTS.md). All cited data are committed. Large working files in runs/ and the literature scratch directory .cache/ are optional. User authorized pushing each commit to origin work. Do not post to any other service.

1. Check 176 in records/cyclic15.tsv. If absent, try `build/modular 176 12 0 > a`, `build/modular 176 11 16000 > b`, `build/core 176 12 7 < a > cores`, then `build/quotient 176 0 6 12 a b 10000 101 300 300000000 "$(head -1 cores)"`. Vary the seed and core. Locally see runs/solutions/176 and runs/solutions/176.log and runs/package.py. Verify the whole range through 180 with both checkers and rerun the order-181 proof. Cross-check the obstruction by a second enumeration. Write the LaTeX note and PDF.
2. Continue modular k = 16. Use pairs under reflection and a centre-deleted row for odd orders, and smaller translation quotients for multiples of 4. Upper obstruction 209 from Gordon. See runs/next for 12-mark libraries. Allow a longer quotient by sampling several leading rows.
3. Pursue H(9,12) at n = 109–114 by cost-ordered exhaustive packing and interval SR(12) using sign choices on reflection pairs. Read the source comparisons before selecting parameters. Finish the bounded parallel runner and provenance registry.

Use one thread per search with at most four concurrent workers and explicit limits such as `ulimit -t 1800 -v 5000000 -f 65536` in a Bash subshell. Never infer nonexistence from a quotient search.
