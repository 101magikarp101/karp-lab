#!/usr/bin/env bash
# Run from the repository root after building the strip and completion solvers.
set -euo pipefail
first="$1"
end="$2"
for ((a=first; a<end; a+=1024)); do
  b=$((a+1024))
  if ((b>end)); then b=$end; fi
  log="runs/z18/edge56-${a}-${b}"
  sed -n "$((a+1)),${b}p" build/edge56-full-distinct.tsv >"$log.corners"
  test "$(wc -l <"$log.corners")" -eq "$((b-a))"
  build/check_z18_regular_strip --list --reorder <"$log.corners" >"$log.strips" 2>"$log.log"
  awk 'NR==FNR { c[FNR-1]=$0; next } { i=$1; $1=""; print c[i] $0 }' "$log.corners" "$log.strips" >"$log.in"
  for w in 198 197; do
    mode=()
    if test "$w" = 197; then mode=(--197-last); fi
    build/z18_regular_finish "${mode[@]}" <"$log.in" >"$log.word$w" 2>"$log.finish$w"
    if test -s "$log.word$w"; then
      python3 verifiers/z18_4.py --min-weight "$w" "$log.word$w"
      build/check_z18_4 --min-weight "$w" "$log.word$w"
      exit 0
    fi
  done
  printf '%s\t%s\t%s\n' "$a" "$b" "$(wc -l <"$log.strips")"
done
