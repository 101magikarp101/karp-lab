# What Lean checks

Run `make lean` from the repository root with
[Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0).
The [toolchain file](../lean-toolchain) selects this version for Elan.
The proof uses only the Lean standard library.

[The development](Cyclic.lean) represents a partition by lists of residues.
Their concatenation must be a permutation of $0,\ldots,n-1$. This rules
out repeated, missing and out-of-range residues. In each class, equal sums
modulo $n$ of two ordered-by-size pairs must have equal first and equal
second summands. The test includes pairs with equal summands.

- `Cyclic.through180` gives a partition into at most 15 classes for every
  positive order up to 180.
- `Cyclic.through202` gives the corresponding result with 16 classes
  through 202. It reuses the first theorem through 180.
- `Cyclic.additional` checks orders 204, 205, 206 and 208 separately.
- `Cyclic.impossible` proves the general counting argument. If each
  Sidon class has size at most $b$ and $kb<n$, then $k$ classes cannot
  cover the group.
- `Cyclic.fifteen` combines these arguments **assuming** that a Sidon
  subset at 181 has at most 12 elements. The two
  [exhaustive searches](../docs/obstruction.md) check this premise
  outside Lean. The theorem takes it as an explicit argument.

The words are embedded from the three TSV files at elaboration time.
Lean looks up each modulus in the second field and takes its witness
from the fifth field. The theorem statements supply the orders and
colour bounds independently. Use `make verify15` and `make verify16` for
the additional checks on the file format and metadata.

The finite computations use `native_decide`, so the trust assumptions
include Lean's compiler and native evaluation. The counting argument is
a proof by induction. No C++ output or precomputed success flag enters
the Lean proof.
