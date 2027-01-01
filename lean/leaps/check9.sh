#!/bin/bash
# Use an already built Leaps in Bounds statement and its pinned Lean toolchain.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
src="$root/submissions/leaps-in-bounds/verified-9-4/formal"
out="$root/build/check9"
name=LeapsInBounds/Proofs/ZarankiewiczUpper9_4
mkdir -p "$out/LeapsInBounds/Proofs"
cd "${1:-$root/.cache/leaps-in-bounds-repo/formal}"
ln -sfn "$PWD/.lake/build/lib/lean/LeapsInBounds/Statements" "$out/LeapsInBounds/Statements"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dep"
done
lean --version
lean --root="$src" -o "$out/$name.olean" "$src/$name.lean"
audit=$(lean "$root/lean/leaps/Audit9.lean")
echo "$audit"
[[ "$audit" == *"depends on axioms: [propext, Classical.choice, Quot.sound]" ]] || exit 1
"$(lean --print-prefix)/bin/leanchecker" -v LeapsInBounds.Proofs.ZarankiewiczUpper9_4
