# Leaps in Bounds submissions

## Kernel certificate for z(9;4) ≤ 61

[verified-9-4/](verified-9-4/) mirrors the two paths to add at the root of
[Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds).
The [proof](verified-9-4/formal/LeapsInBounds/Proofs/ZarankiewiczUpper9_4.lean)
and [certificate](verified-9-4/certificates/zarankiewicz/zarankiewicz-9-4-upper-61.yml)
are for a separate PR from the attestation below. The local replay passed.
Only the upstream verifier can award verified status.

The result is known from [Collins et al., Table 5](https://arxiv.org/abs/1604.01257).
Upstream revision `8d44f667e7128c6129b53d4ce1a2cc069ecd752e` already has
a verified lower witness for 61. This proof supplies the matching upper bound.

Run `bash lean/leaps/check9.sh /absolute/path/to/leaps-in-bounds/formal`
from Karp Lab with Lean 4.36.0 and the upstream Zarankiewicz statement
already built. It compiles the proof in isolation, checks its exported type
and three standard axioms, then runs Lean's kernel replay. No search data
or native evaluation is needed.

Suggested PR title — Certify the known upper bound z(9;4) ≤ 61 in Lean

Every four rows must have zeros in at least six columns. Assuming at most
19 zeros, repeatedly remove a row with at most one zero and a used column
containing that zero when present. With k rows now needed to cover k+2
columns, at least 2k remaining rows have exactly two zeros if peeling stops.
The proof groups these rows into disjoint sets of at most k−1 rows, each
requiring an extra column, and rules out the resulting packing.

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
