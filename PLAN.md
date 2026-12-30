# Active Campaign Plan

## Completed · Balanced Zarankiewicz $z(18,18;4,4) = 196$
Doubly verified on 30 December 2026. See [paper/z18/z18-eq196.pdf](paper/z18/z18-eq196.pdf), [docs/z18.md](docs/z18.md), and [RESULTS.md](RESULTS.md).

## Active · Asymmetric Book Ramsey Number $R(B_5, B_{20})$
Verified global bounds on *Leaps in Bounds*: **$46 \le R(B_5, B_{20}) \le 50$** (`book-ramsey-5-20-lower-46` Dec 15, 2026; `book-ramsey-5-20-upper-50` Dec 25, 2026, Lean 4). Every $(B_5, B_{20})$-free witness on $N \ge 46$ vertices sets a **new lower bound** ($R(B_5, B_{20}) \ge N+1$).

1. **Construction attacks** (current best: `N=45` **cost 0 PASS**, **`N=46` cost 15** — 15 bad red edges by 1, 0 bad blue pairs!):
   - Exhaustive symmetric Cayley sweeps on $\mathbb{Z}_{46}, \mathbb{Z}_{47}, \mathbb{Z}_{48}, \mathbb{Z}_{49}, \mathbb{Z}_7^2$: **0 witnesses**.
   - Break symmetry of `experiments/b5_20/n46_3c15_cost15.txt` (`3×C15+1`, `cost=15`) into `9×C5+1` (`Z_5`), `15×C3+1` (`Z_3`), or conflict-guided Tabu / Metal GPU Orbit-Tabu to close `N=46` to `cost=0` (and extend to `N=47, 48, 49`).
   - Metal GPU v2 (`solvers/b5_20_gpu_v2.metal`) with single-flip + hinge + degree-preserving 2-switches + per-chain temperature ladder.
2. **Upper-bound / structural attacks** (to tighten $R(B_5, B_{20}) \le 49$ or lower):
   - Spectral / SDP / eigenvalue-moment bounds adapting the $N=50$ rooted-cut & sign-sum method.
3. **Verification**: every candidate witness must pass independent verification (`verifiers/b5_20_check.py` + independent C++ checker); any upper bound requires two distinct independent checks.
