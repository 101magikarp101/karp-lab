# Results and provenance

## Reproduced constructions · 27 December 2026

Both [unordered sums](verifiers/sums.py) and [directed displacements](verifiers/differences.cpp) accepted all 180 imported certificates. See [sources and formats](problems/README.md) and run `make benchmark`.

| Input | Count | Scope |
|---|---:|---|
| Yang, Appendix A | 154 | Every cyclic order from 1 through 154 with at most 14 colours |
| Roldán-Pensado, Raggi and Garibay | 13 | Interval partitions for 8–20 colours, including [154] with 12 |
| Xiu, Fan and Liang | 13 | Disjoint rulers, including H(9,12)≤115 and H(11,13)≤148 |

These are reproductions. They do not check nonexistence claims. The H(9,13) row in Xiu et al. Table IV reaches 136, one larger than the comparison value in Table II. No claim that the shorter object is impossible.

## Upper control for the cyclic problem

The [order-181 replay](docs/obstruction.md) rules out a 13-set, reproducing the known implication M(15) ≤ 181. A constructive lower bound needs a separate certificate for every smaller order.
