#!/bin/bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd); main=${1:-Main180}; thm=${2:-upper180}; jobs=${3:-4}
up="$root/.cache/leaps-pr"; formal="$up/formal"; out="$root/build/package_z17"; lib="$out/lib"
name=LeapsInBounds.Proofs.Zarankiewicz17; dir=LeapsInBounds/Proofs/Zarankiewicz17
mkdir -p "$lib/$dir"; python3 "$root/lean/leaps/z17/package.py" "$main" "$thm" "$out"
ln -sfn "$formal/.lake/build/lib/lean/LeapsInBounds/Statements" "$lib/LeapsInBounds/Statements"
export LEAN_PATH="$lib"; for dep in "$formal"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$dep"; done
export out lib dir; cd "$formal"
one(){ [ -n "${INCREMENTAL:-}" ] && [ -f "$lib/$dir/$1.olean" ] && [ "$lib/$dir/$1.olean" -nt "$out/$dir/$1.lean" ] && { echo "$1 (cached)"; return 0; }; s=$(date +%s); lean --root="$out" -o "$lib/$dir/$1.olean" "$out/$dir/$1.lean" > "$out/$1.log" 2>&1 || { echo "FAIL $1"; head -20 "$out/$1.log"; exit 1; }; echo "$1 $(( $(date +%s)-s ))s"; }
export -f one
s=$(date +%s)
while read -r level; do printf '%s\n' $level | xargs -P "$jobs" -I{} bash -c 'one {}'; done < "$out/order.txt"
echo; echo "build $(( $(date +%s)-s ))s"
echo "[{\"id\":\"c\",\"statementModule\":\"LeapsInBounds.Statements.Zarankiewicz\",\"statement\":\"LeapsInBounds.Zarankiewicz.UpperBound\",\"args\":[17,4,${thm#upper}],\"proofModule\":\"$name.$main\",\"theorem\":\"$name.$thm\"}]" > "$out/input.json"
[ -n "${SKIP_REPLAY:-}" ] && exit 0
time=/usr/bin/time; $time -l lean --run "$up/scripts/check_lean.lean" "$out/input.json" 2> "$out/time.txt" | tee "$out/result.json"
grep "real\|maximum resident" "$out/time.txt"
[ "$(cat "$out/result.json")" = "{}" ] && echo "accepted: $thm"
