#!/bin/bash
# compile the outside-column modules with the cached Lean 4.36.0 toolchain (core Lean only)
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd); out="$root/build/outside"; mkdir -p "$out"
cd "$root/.cache/leaps-in-bounds-repo/formal"; export LEAN_PATH="$out"
for m in "${@:-Cover Hit Link}"; do for f in $m; do lean --root="$root/lean/leaps/outside" -o "$out/$f.olean" "$root/lean/leaps/outside/$f.lean"; done; done
