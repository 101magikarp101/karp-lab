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

## Attestation package for z(18;4) ≤ 196

This directory contains the ready-to-submit **attested Lean certificate** for
**`zarankiewicz-18-4`** (`z(18, 18; 4, 4) <= 196`), improving the current
Leaps in Bounds upper bound from **204** (`zarankiewicz-18-4-upper-204.yml`)
to the exact value **196**.

## Included certificate

- [`zarankiewicz-18-4-upper-196.yml`](zarankiewicz-18-4-upper-196.yml) — formatted
  for `certificates/zarankiewicz/zarankiewicz-18-4-upper-196.yml` in
  [`daniel-munro/leaps-in-bounds`](https://github.com/daniel-munro/leaps-in-bounds),
  pinned to commit `978b3bd1753962bf8f173d934e0166cd88079394` of this repository.

## Why attested (and what is verified)

- Leaps in Bounds' in-repo `verified` Lean tier runs pure-kernel Lean `v4.36.0`
  without `native_decide` within a ~1 hour CI budget.
- Our proof is a complete **pure-Lean 4.24.0** formalization of a 296-shard
  exhaustive search (`40` width-10 + `256` width-11 shards) compiled strictly
  from Lean-emitted C (`lean -c` + `leanc -O3`, ~6.7 hours active wall time on
  10 Apple M3 Pro cores, zero external C++/Metal/Python trust), with axioms
  `[propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]`.
- Per [`certificates/README.md`](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/README.md#attestations),
  such external/computational Lean proofs are submitted as **attested**
  certificates with `lean.url` and `attestation.checker` pinned to a full commit
  hash.

## How to submit the Pull Request

1. Make sure this repository is **public** on GitHub so Leaps in Bounds
   maintainers and reviewers can inspect commit
   `978b3bd1753962bf8f173d934e0166cd88079394` (specifically
   `lean/z18/Exact.lean` and `lean/z18/verify.sh`).
2. Fork and clone `daniel-munro/leaps-in-bounds`:
   ```bash
   git clone https://github.com/<your-username>/leaps-in-bounds.git
   cd leaps-in-bounds
   ```
3. Copy the certificate file into place:
   ```bash
   cp /path/to/karp-lab/submissions/leaps-in-bounds/zarankiewicz-18-4-upper-196.yml \
     certificates/zarankiewicz/zarankiewicz-18-4-upper-196.yml
   ```
4. Validate locally against Leaps in Bounds' schema checker:
   ```bash
   python3 scripts/check_certificates.py
   ```
5. Commit, push to your fork, and open a Pull Request against
   `daniel-munro/leaps-in-bounds:main` titled e.g.:
   `Add attested Lean upper bound z(18; 4) <= 196 (exact value)`.
