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
- `Cyclic.through208` gives the corresponding result with 16 classes
  for every positive order up to 208. It reuses the first theorem through 180.
- `Cyclic.impossible` proves the general counting argument. If each
  Sidon class has size at most $b$ and $kb<n$, then $k$ classes cannot
  cover the group.
- `Cyclic.fifteen` combines these arguments **assuming** that a Sidon
  subset at 181 has at most 12 elements. The theorem takes that
  premise as an explicit argument. The separate `make lean181` target
  proves the premise and applies the theorem.
- `Cyclic.sixteen` establishes `FirstFailure 16 209` given a bound of
  13 marks at 209. The separate `make lean209` target proves the bound
  and applies this theorem with no size hypothesis.

The words are embedded from the three TSV files at elaboration time.
Lean looks up each modulus in the second field and takes its witness
from the fifth field. The theorem statements supply the orders and
colour bounds independently. Use `make verify15` and `make verify16` for
the additional checks on the file format and metadata.

The finite computations use `native_decide`, so the trust assumptions
include Lean's compiler and native evaluation. The counting argument is
a proof by induction. No C++ output or precomputed success flag enters
the Lean proof.

## Proving size bounds

Run `make lean-search` to compile [the finite search](Search.lean) and
check the [proofs about distance masks and pruning](SearchSound.lean).
The theorem `Cyclic.Search.Safe.run_ok` proves that the search finds
any safe target of at least the requested size, provided it lies in
the domain and contains all required marks. Safety here means that
distinct unordered pairs have disjoint distance masks and no triple
in the target is forbidden. The proof follows the target through
pruning and selects its first available mark at each branching step.
It needs no assumption about the order of the target.

[Distances.lean](Distances.lean) proves distance separation from
`Cyclic.Sidon` for orders below 256. Distances below 128 occupy distinct
bits. A collision forces one of two modular sum equalities after a
possible reversal of the second pair. The Sidon condition then
identifies the two unordered pairs.

[Affine.lean](Affine.lean) proves that a change of coordinates with an
explicit inverse preserves a ruler. [Normalize.lean](Normalize.lean)
tabulates candidate inverse scales and forbidden triples. The
[case reduction](Cases.lean) checks an inverse by multiplication
before using it to send a pair to 0 and 1. It splits the search
into four cases.

1. A third mark can be sent to 3. Require the marks 0, 1 and 3.
2. The first case failed, but a third mark can be sent to 4. Require
   0, 1 and 4, and exclude all triples that normalize to 0, 1 and 3.
3. Neither type of triple occurs, but a pair can be normalized.
   Require 0 and 1 and exclude both triple types.
4. No pair has a usable inverse. Translate any mark to 0 and retain
   only differences without a verified inverse. Even a missing entry
   in the inverse table would be covered by this last search.

The theorem `Cyclic.Search.bound_of_runs` turns four negative results
into a size bound. The [small controls](SearchTests.lean) include a
complete example at order 9 and a positive case in the residual domain
at 21. Both the completeness and case reduction proofs use only
`propext`, `Classical.choice` and `Quot.sound`. The separate evaluation
of the large finite instances uses `native_decide`.

## Checking order 181

On Linux with GNU Make 4.3 or later, run `make lean181` from the
repository root. This builds the search, checks the positive
certificates and evaluates all four cases for 13 marks. The
[largest case](Triple181.lean) and [remaining cases](Bound181.lean)
are checked separately so the build can reuse completed work.

The Makefile runs `lean -c` on the search and table definitions, then
uses the matching `leanc` to compile shared libraries. Lean loads
these generated definitions for the large evaluations. No handwritten
C or C++ is linked into them. Use `make LB=build/fresh-lean lean181`
to repeat the proof with an empty build directory.

The resulting theorem is `Cyclic.firstFailure15 : FirstFailure 15 181`.
It takes no size hypothesis. The compiler trust described above applies
to both the colourings and the finite exclusions.

## Checking order 209

Run `make lean209` to check the [largest normalized case](Triple209.lean)
and [the rest of the proof](Bound209.lean). It follows the same four
cases with 14 marks. The modulus is composite, so handling nonunit
differences matters. The theorem `Cyclic.size209` proves the bound of
13 marks. Then `Cyclic.firstFailure16 : FirstFailure 16 209` proves
$M(16) = 209$ without an external size hypothesis, using the same
compiler trust as at 181.

[Profile.lean](Profile.lean) proves the separate counting step for
order 207. Given a size bound of 13 at that order, the list of class
sizes in any valid partition must be a permutation of one 12 and
fifteen 13s. Check this implication with `make lean-search`.

## Checking the Zarankiewicz certificate and slack count

Run `make lean-z18` to check [Z18.lean](z18/Z18.lean). The theorem
`Z18.benchmark196` evaluates the stored square and checks that it
has 196 marks and that each set of four rows has at most three
common columns. This evaluation uses `native_decide`.

The theorem `Z18.ten_tight_vertices` proves the tight-vertex count
for weight 197 from the degree sum, path-count identity and local
load caps. The finite searches that establish the caps are replayed
separately. See [the weight-197 proof](../docs/z18.md#tight-vertices-at-weight-197).

The same target checks [Z18Eq196.lean](z18/Z18Eq196.lean) with Lean 4.24.0.
Its conditional theorem proves monotonicity by deleting one edge at a time,
the ordered-tail bound, both matrix counting identities, and the final
contradiction. The explicit remaining obligation `FiniteChecks` requires
all selections of at most eleven neighbours on each side of a free
weight-197 square to satisfy the cap table. It counts full degrees, so
the bound for k selected neighbours is cap(k) + k. The search logs do
not discharge this obligation in Lean.

Run `make lean-z18-pack` to check the 57 stored width-eleven survivors
using Lean-generated native code. The only input is the row masks.
[Pack](z18/Pack.lean) constructs the 18-bit columns with the anchor at
bit 17 and enumerates every 18-bit outside mask of size at least ten.
[PackSound](z18/PackSound.lean) proves that a successful check bounds
the total weight of any ordered list satisfying the bitmask constraints,
including repetitions. At each recursive step the largest remaining
mask must meet the average. When the average falls to nine or below it reopens the full
18-bit domain. The checker sorts arbitrary admissible packings in the
proof and verifies the equivalence of its parallel and sequential tests. [Survivors](z18/Survivors.lean) applies the proof with
seven outside columns and target 76, via `native_decide`.

This trusts Lean's native compiler. This step establishes neither input
coverage nor the bridge from arbitrary matrices to the mask constraints.
No external C++ or Metal decision is imported as a proof.

[Small.lean](z18/Small.lean) now discharges widths zero through eight
from the actual matrix condition. It counts four-column selections in
both directions, separates the full anchor, then checks linear lower
bounds for the binomial coefficients. Theorem `exactFromLarge` needs
only the single-orientation predicate `Large` for widths 9 through 11.

### Lean-only upper bound work

`bash lean/z18/replay.sh` builds the prerequisites and runs 40 width-ten
shards. Each theorem computes from scratch using Lean's native compiler.
The solver in Certified10 is the version covered by Fast10Sound.
A resume is valid only for unchanged sources, dependencies and toolchain.
`bash lean/z18/eleven.sh` builds the extension proof after the common
prerequisites are available. It includes the symmetry-pruned first-row-9 check.
`Reduction.lean` lists the remaining hypotheses. A successful build of this
module alone is **not** a proof of the exact value. The row masks in the
old replay files are unnecessary for the upper bound path.

### Full pure-Lean proof of $z(18,18;4,4) = 196$ (VERIFIED)

Run `bash lean/z18/verify.sh` from the repository root with Lean 4.24.0. For a
compatible interrupted build use `bash lean/z18/verify.sh resume` after the
shared modules have built. The wrapper checks SHA-256 hashes of all inputs.
All algorithms, soundness proofs, and finite evaluations are written in Lean
and compiled only from Lean-emitted C (`lean -c` + `leanc -O3`); no external
C++, Metal, or Python code enters the proof.

- **40 width-ten evaluations** (`lean/z18/shards10/W10_*.lean` → `Width10.olean`, proved sound by `Fast10Sound.lean`).
- **256 width-eleven evaluations** (`Generate.lean` → `Part7_0..127`, `Part8_0..127` → `Verified.olean`, accelerated by the formally verified `SmallPool` `UInt64`-bitmask DFS in `Pool.lean`/`PoolSound.lean` and hitting-set support generator in `Projected.lean`/`ProjectedSound.lean`).
- **Final theorems** in [Exact.lean](z18/Exact.lean): `Z18Eq196.exact196` and `Z18Eq196.upper_18_4_196` (matching `LeapsInBounds.Zarankiewicz.UpperBound 18 4 196`).
- **Verified axioms** (printed by `Exact.lean`): `[propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]` — zero `sorryAx`, zero custom axioms.

## Kernel-only work on z(18;4)

**[leaps/kernel](leaps/kernel) proves z(18;4) ≤ 200 in the kernel** (`Karp.upper200`
in [Main200.lean](leaps/kernel/Main200.lean), standard axioms only). `source
lean/leaps/kernel/env.sh; comp Main200` compiles one module, and
`bash lean/leaps/kernel/package.sh` builds the whole package and runs the Leaps
checker on it (112 s replay).

| Modules | Content |
|---|---|
| `Reduce`, `Weights201` | zero-sum line scores: which loads have to be excluded |
| `Pack`, `Light` | packed search over rows of size at most 6 |
| `Swap`, `Heavy` | stored tree of larger rows, with symmetry witnesses |
| `Leaf`, `Out`, `Cap` | a complete core leaves too little room outside |
| `Gen`, `Tab10`, `Tab11`, `Tree112` | generated tables and tree, not trusted |
| `Search`, `Facts`, `Ten`, `Eleven`, `Lights*`, `Cap11` | the two searches |
| `Match`, `Main200` | the Leaps statement and the final theorem |

Older kernel work:

[leaps/exact](leaps/exact) reduces 196 to two open load caps and
[leaps/outside](leaps/outside) excludes single cores. Check them with
`bash lean/leaps/exact/check.sh` and `bash lean/leaps/outside/check.sh`, adding
`Bench` to the second for the 100 sample cores. Both need the cached Leaps
checkout. [leaps/z200](leaps/z200) is a fast search engine without a soundness
proof. There is no kernel proof of 196. See [NEXT_STEPS.md](../NEXT_STEPS.md).
