# What Lean checks

Run `make lean` from the repository root with
[Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0).
The [toolchain file](../lean-toolchain) selects this version for Elan.
The proof uses only the Lean standard library. The Makefile also
recognizes a local release in `.cache/lean-4.24.0-linux/`. To select
a different installation, use `make lean LEAN=/path/to/lean`.

[The development](Cyclic.lean) represents a partition by lists of residues.
Their concatenation must be a permutation of $0,\ldots,n-1$. This rules
out repeated, missing and out-of-range residues. In each class, equal sums
modulo $n$ of two pairs in nondecreasing order must have equal first and equal
second summands. The test includes pairs with equal summands.

- `Cyclic.through180` gives a partition into at most 15 classes for every
  positive order up to 180.
- `Cyclic.through206` gives the corresponding result with 16 classes
  through 206. It reuses the first theorem through 180.
- `Cyclic.at208` verifies order 208 separately.
- `Cyclic.impossible` proves the general counting argument. If each
  Sidon class has size at most $b$ and $kb<n$, then $k$ classes cannot
  cover the group.
- `Cyclic.fifteen` combines these arguments **assuming** that a Sidon
  subset at 181 has at most 12 elements. The two
  [exhaustive searches](../docs/obstruction.md) check this premise
  outside Lean. The theorem takes it as an explicit argument.
- `Cyclic.sixteen` proves that the first failure is 207 or 209 **assuming**
  the published bound of 13 marks at 209. If a colouring exists at 207,
  the separate certificate at 208 leaves 209 as the first failure.

The words are embedded from the three TSV files at elaboration time.
Lean looks up each modulus in the second field and takes its witness
from the fifth field. The theorem statements supply the orders and
colour bounds independently. Use `make verify15` and `make verify16` for
the additional checks on the file format and metadata.

The finite computations use `native_decide`, so the trust assumptions
include Lean's compiler and native evaluation. The counting argument is
a proof by induction. No C++ output or precomputed success flag enters
the Lean proof.

## Work in progress on upper bounds

Run `make lean-search` to compile [the finite search](Search.lean) and
check the [proofs about distance masks and pruning](SearchSound.lean).
The theorem `Cyclic.Search.Safe.run_ok` proves that the search finds
any safe target of at least the requested size, provided it lies in
the domain and contains all required marks. Safety here means that
distinct unordered pairs have disjoint distance masks and no triple
in the target is forbidden. The proof follows the target through
pruning and selects its first available mark at each branching step.
It needs no assumption about the order of the target.

[Small controls](SearchTests.lean) check positive and negative examples
and print the axioms of this theorem. The completeness proof uses
only `propext`, `Classical.choice` and `Quot.sound`.

The remaining steps before removing the size hypotheses are as follows.

1. Derive distance separation from `Cyclic.Sidon` and show that distinct
   distances below 128 give disjoint masks.
2. Prove that affine normalizations preserve the Sidon property and
   cover all cases. In the absence of a unit difference one can translate
   one mark to zero and restrict the domain to zero and the nonunits.
3. Check the resulting finite searches in Lean and derive `SizeBound`,
   starting with order 181.

A successful compilation of these modules alone is not an exhaustive
search. The existing `make lean` target remains independent of them.
