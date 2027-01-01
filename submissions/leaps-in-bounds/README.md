# Leaps in Bounds submissions

## Kernel certificates for z(9;4) ≤ 61 and z(11;5) ≤ 98

[The kernel package](kernel/) mirrors three paths to add at the root of
[Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds).
Submit the [shared Lean module](kernel/formal/LeapsInBounds/Proofs/ZarankiewiczOdd.lean)
and [both YAML certificates](kernel/certificates/zarankiewicz/) together.
Keep the separate 196 attestation below out of this PR.
Only upstream verification can award verified status.

Both results are known from [Collins et al., Tables 5 and 6](https://arxiv.org/abs/1604.01257).
Upstream revision `8d44f667e7128c6129b53d4ce1a2cc069ecd752e` already has
verified lower witnesses for 61 and 98. These proofs supply the matching upper bounds.

Run `bash lean/leaps/checkOdd.sh /absolute/path/to/leaps-in-bounds/formal`
from Karp Lab with Lean 4.36.0 and the upstream Zarankiewicz statement
already built. It compiles the proof in isolation, checks both exported types
and their standard axioms, then runs Lean's kernel replay. No search data
or native evaluation is needed.

Suggested PR title — Certify z(9;4) ≤ 61 and z(11;5) ≤ 98 in Lean

For n = 2t+1, every t rows must have zeros in at least t+2 columns.
Assuming at most 19 or 22 zeros respectively, repeatedly remove a row with
at most one zero and a used column containing that zero when present.
If peeling stops with k rows needed to cover k+2 columns, the zero budget
forces many rows with exactly two zeros. A packing argument groups those
rows into blocks of at most k−1 rows with disjoint column sets. Each block
requires at least one extra column, contradicting the number available.

## Full result z(18;4) = 196

[Upper certificate](zarankiewicz-18-4-upper-196.yml) ·
[Proof and audit instructions](../../lean/leaps/full/README.md)

The verified [lower witness](https://github.com/daniel-munro/leaps-in-bounds/blob/1bf4f601dffc5bf15007cc0777259680ae8753b2/certificates/zarankiewicz/zarankiewicz-18-4-lower-196.yml)
is already upstream. The matching upper bound requires the attested tier
because it uses native evaluation. No new lower certificate is needed.

The pinned Karp Lab links are private. Before external submission, provide
reviewers access to the exact source files. A separate proof-only repository
can preserve the privacy of unrelated work. If used, repin all three links
to that repository and its actual full commit SHA. The sole PR file goes in
`certificates/zarankiewicz/zarankiewicz-18-4-upper-196.yml`.

To export the proof sources locally from the Karp Lab root, run

```sh
git archive --format=zip -o build/z18-exact-196.zip 289869e3f4b3986d877e3d8e35c1c80419601230 lean-toolchain lean/z18 lean/leaps/full
```

Suggested PR title — Attest the matching upper bound z(18;4) ≤ 196
