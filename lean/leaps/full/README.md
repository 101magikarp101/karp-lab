# Exact z(18;4) = 196

The two halves have different trust requirements.

* Lean 4.24.0 proves both bounds in `lean/z18/Exact.lean`. The upper proof uses
  296 native search shards and depends on Lean's compiler. Allow several hours
  for a fresh build. Run `bash lean/z18/verify.sh` at the source root.
  Resume an interrupted build with `bash lean/z18/verify.sh resume` only
  when its input manifest matches.
* Lean 4.36.0 independently checks Muhammad Dawood's 196-one matrix in the
  kernel. For each of the 3,060 four-row subsets it counts the common columns.
  It also proves the equivalence of the list formulation to the official
  Leaps in Bounds upper statement. The upper premise of
  `Karp196.exact_of_list_upper` remains explicit in this toolchain.

After the full build, run the following from the same source root.

```sh
bash lean/leaps/full/check.sh /absolute/path/to/leaps-in-bounds/formal
```

Use an existing build of the [trusted statement](https://github.com/daniel-munro/leaps-in-bounds/blob/1bf4f601dffc5bf15007cc0777259680ae8753b2/formal/LeapsInBounds/Statements/Zarankiewicz.lean)
and its pinned Mathlib dependencies. The check regenerates and compares
shard sources, rebuilds the final aggregations from existing shard objects,
and typechecks the 4.24 theorem against `Statement196.lean`. On 4.36 it
elaborates that same source file, proves the equivalence and lower bound,
and replays the two local modules with Lean's kernel checker. This step
does not repeat the expensive shard evaluations or transfer proof objects
between incompatible Lean versions. It assumes the local shard objects
came from a successful build. For independent review start with a clean
directory and run the full build first.
