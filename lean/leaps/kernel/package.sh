#!/bin/bash
# Build the package in build/package and run the upstream checker, which replays it in the kernel.
# usage: [UNUSED=file] package.sh [main module] [theorem] [jobs]   (UNUSED: output of unused.lean)
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd); main=${1:-Main200}; thm=${2:-upper200}; jobs=${3:-4}
up="$root/.cache/leaps-pr"  # Lean 4.37.1
formal="$up/formal"; out="$root/build/package_${thm}"; lib="$out/lib"
folder=Zarankiewicz18; [ "$main" = Main200 ] || folder=Zarankiewicz18Upper${thm#upper}
name=LeapsInBounds.Proofs.$folder; dir=LeapsInBounds/Proofs/$folder
mkdir -p "$lib/$dir"; python3 "$root/lean/leaps/kernel/package.py" "$main" "$thm" "$out" ${UNUSED:-}
ln -sfn "$formal/.lake/build/lib/lean/LeapsInBounds/Statements" "$lib/LeapsInBounds/Statements"
export LEAN_PATH="$lib"; for dep in "$formal"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$dep"; done
export out lib dir; cd "$formal"
one(){ s=$(date +%s); lean --root="$out" -o "$lib/$dir/$1.olean" "$out/$dir/$1.lean" > "$out/$1.log" 2>&1 || { echo "FAIL $1"; head -5 "$out/$1.log"; exit 1; }; echo "$1 $(( $(date +%s)-s ))s"; }
export -f one
s=$(date +%s)
while read -r level; do printf '%s\n' $level | xargs -P "$jobs" -I{} bash -c 'one {}' || exit 1; done < "$out/order.txt" | tr '\n' ' '
echo; echo "build $(( $(date +%s)-s ))s"
echo "[{\"id\":\"c\",\"statementModule\":\"LeapsInBounds.Statements.Zarankiewicz\",\"statement\":\"LeapsInBounds.Zarankiewicz.UpperBound\",\"args\":[18,4,${thm#upper}],\"proofModule\":\"$name.$main\",\"theorem\":\"$name.$thm\"}]" > "$out/input.json"
[ -n "${SKIP_REPLAY:-}" ] && exit 0
time=/usr/bin/time; $time -l lean --run "$up/scripts/check_lean.lean" "$out/input.json" 2> "$out/time.txt" | tee "$out/result.json"
grep "real\|maximum resident" "$out/time.txt"
[ "$(cat "$out/result.json")" = "{}" ] && echo "accepted: $thm"
