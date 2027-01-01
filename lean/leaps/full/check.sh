#!/bin/bash
# Requires the completed Lean 4.24 build and a built upstream statement on 4.36.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
src="$root/lean/leaps/full"
formal=${1:-"$root/.cache/leaps-in-bounds-repo/formal"}
pure="$root/build/pure"
out="$root/build/full"
mkdir -p "$out/native" "$out/parts" "$out/shards10"
export LEAN_PATH="$pure/parts:$pure:$out/native"
lean --version
lean --run lean/z18/Generate.lean shards10 "$out/shards10"
lean --run lean/z18/Generate.lean "$out/parts" 128
for file in "$out"/{parts,shards10}/*.lean; do
  cmp "$file" "$pure/${file#"$out/"}"
  test -s "$pure/$(basename "$(dirname "$file")")/$(basename "$file" .lean).olean"
done
echo "Matched generated sources. Rechecking the final aggregations."
export LEAN_PATH="$out/native:$pure/parts:$pure"
lean --root=lean/z18 -o "$out/native/Width10.olean" lean/z18/Width10.lean
lean --root="$out/parts" -o "$out/native/Verified.olean" "$out/parts/Verified.lean"
lean --root=lean/z18 -o "$out/native/Exact.olean" lean/z18/Exact.lean
lean --root="$src" -o "$out/native/Statement196.olean" "$src/Statement196.lean"
audit=$(lean --root="$src" "$src/CheckExact.lean")
echo "$audit"
[[ "$audit" == *"[propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]" ]]

cd "$formal"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dep"
done
lean --version
lean --root="$src" -o "$out/Statement196.olean" "$src/Statement196.lean"
audit=$(lean --root="$src" -o "$out/Match196.olean" "$src/Match196.lean")
echo "$audit"
for theorem in match196 lower196 exact_of_list_upper; do
  grep -Fq "$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$audit"
done
"$(lean --print-prefix)/bin/leanchecker" -v Statement196 Match196
