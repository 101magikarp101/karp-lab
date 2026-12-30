# Active Campaign Plan

## Completed · Balanced Zarankiewicz $z(18,18;4,4) = 196$
Doubly verified on 30 December 2026. See [paper/z18/z18-eq196.pdf](paper/z18/z18-eq196.pdf), [docs/z18.md](docs/z18.md), and [RESULTS.md](RESULTS.md).

## Active · Asymmetric Book Ramsey Number $R(B_5, B_{20})$
Deciding the 1-number gap **$49 \le R(B_5, B_{20}) \le 50$**: does a 49-vertex simple graph exist with every red edge in $\le 4$ triangles and every blue non-edge in $\le 19$ blue triangles?

1. **Construction attacks** (to prove $R(B_5, B_{20}) = 50$):
   - Algebraic / quotient sweeps ($\mathbb{Z}_{49}$, $\mathbb{Z}_7 \times \mathbb{Z}_7$ done — 0 witnesses; next: $\mathbb{F}_{49}$ cyclotomic, 2-block / 3-block / 7-block circulants, strongly-regular-like seeds).
   - 14-core Metal GPU massive parallel Tabu / Simulated Annealing with guided conflict flips and structured $(A, B, v_0)$ seeds (`G[A]` max degree $\le 4$, `G[B]` min degree $\ge 28 - d$).
2. **Upper-bound / structural attacks** (to prove $R(B_5, B_{20}) = 49$):
   - Spectral / SDP / eigenvalue-moment bounds adapting the $N=50$ rooted-cut & sign-sum method to $N=49$.
   - Degree-profile and common-neighbour double-counting constraints.
3. **Verification**: every candidate witness must pass independent verification (`verifiers/b5_20_check.py` + independent C++ checker); any upper bound requires two distinct independent checks.
