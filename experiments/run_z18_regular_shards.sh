#!/usr/bin/env bash
# Run from the repository root after building the strip and completion solvers.
set -euo pipefail
if (( $# < 2 || $# > 3 )); then
  echo "usage: run_z18_regular_shards.sh begin end [--orient]" >&2
  exit 2
fi
first="$1"
end="$2"
orient=false
if (( $# == 3 )); then
  if [[ "$3" != --orient ]]; then
    echo "unknown option: $3" >&2
    exit 2
  fi
  orient=true
fi
if [[ ! "$first" =~ ^(0|[1-9][0-9]*)$ || ! "$end" =~ ^[1-9][0-9]*$ ]] ||
   (( first >= end || end > 146688 )); then
  echo "invalid half-open range of weight-56 representatives" >&2
  exit 2
fi
for ((a=first; a<end; a+=1024)); do
  b=$((a+1024))
  if ((b>end)); then b=$end; fi
  log="runs/z18/edge56-${a}-${b}"
  if "$orient"; then
    sed -n "$((a+1)),${b}p" build/edge56-full-distinct.tsv |
      python3 verifiers/z18_edge_orient.py >"$log.corners"
  else
    sed -n "$((a+1)),${b}p" build/edge56-full-distinct.tsv >"$log.corners"
  fi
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
