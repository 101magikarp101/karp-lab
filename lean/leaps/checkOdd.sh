#!/bin/bash
# Use an already built Leaps in Bounds statement and its pinned Lean toolchain.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
src="$root/submissions/leaps-in-bounds/kernel/formal"
out="$root/build/checkOdd"
name=LeapsInBounds/Proofs/ZarankiewiczOdd
mkdir -p "$out/LeapsInBounds/Proofs"
cd "${1:-$root/.cache/leaps-in-bounds-repo/formal}"
ln -sfn "$PWD/.lake/build/lib/lean/LeapsInBounds/Statements" "$out/LeapsInBounds/Statements"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dep"
done
lean --version
lean --root="$src" -o "$out/$name.olean" "$src/$name.lean"
audit=$(lean "$root/lean/leaps/AuditOdd.lean")
echo "$audit"
for theorem in upper_9_4_61 upper_11_5_98; do
  echo "$audit" | grep -Fq "$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" || exit 1
done
"$(lean --print-prefix)/bin/leanchecker" -v LeapsInBounds.Proofs.ZarankiewiczOdd
