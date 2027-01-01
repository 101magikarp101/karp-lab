#!/bin/bash
# No native evaluations. Requires only the prebuilt upstream statement and Mathlib.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
src="$root/lean/leaps/exact"
out="$root/build/kernel196"
mkdir -p "$out"
cd "${1:-$root/.cache/leaps-in-bounds-repo/formal}"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$dep"; done
lean --version
modules=(Statement196 Match196 Base196 Quad QuadSound Seed9 Nine Finish196)
for name in "${modules[@]}"; do
  dir="$src"
  case "$name" in Statement196|Match196) dir="$src/../full";; esac
  echo "Checking $name"
  lean --root="$dir" -o "$out/$name.olean" "$dir/$name.lean" | tee "$out/$name.log"
done
for pair in 'Nine Z18Eq196.Quad.width9' 'Finish196 Karp196.exact_of_loads'; do
  grep -Fq "'${pair#* }' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/${pair%% *}.log"
done
# Run the two heavier replay jobs separately to bound peak memory.
checker="$(lean --print-prefix)/bin/leanchecker"
"$checker" -v Statement196 Match196
"$checker" -v Base196 Quad QuadSound Nine Finish196
"$checker" -v Seed9
