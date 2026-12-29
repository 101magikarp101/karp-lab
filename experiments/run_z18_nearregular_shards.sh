#!/usr/bin/env bash
# Run from the repository root after building both strip and completion checkers.
set -euo pipefail
if (( $# < 4 || $# > 5 )); then
  echo "usage: run_z18_nearregular_shards.sh corners.tsv weight begin end [--columns-only|--least-anchor]" >&2
  exit 2
fi
corners="$1"
weight="$2"
first="$3"
end="$4"
mode=""
if (( $# == 5 )); then
  case "$5" in
    --columns-only) mode="-columns" ;;
    --least-anchor) mode="-least" ;;
    *) exit 2 ;;
  esac
fi
if [[ ! "$weight" =~ ^(56|57|58|59|60)$ ||
      ! "$first" =~ ^(0|[1-9][0-9]*)$ ||
      ! "$end" =~ ^[1-9][0-9]*$ ]] ||
   (( first >= end || end > $(wc -l <"$corners") )); then
  echo "invalid corner range" >&2
  exit 2
fi
for ((a=first; a<end; a+=512)); do
  b=$((a+512))
  if ((b>end)); then b=$end; fi
  log="runs/z18/nearregular${mode}-${weight}-${a}-${b}"
  sed -n "$((a+1)),${b}p" "$corners" >"$log.corners"
  test "$(wc -l <"$log.corners")" -eq "$((b-a))"
  if [[ "$mode" == -columns ]]; then
    build/check_z18_nearregular_columns --near-regular --list <"$log.corners" >"$log.strips" 2>"$log.strip-log"
    strips=$(wc -l <"$log.strips")
  elif [[ "$mode" == -least ]]; then
    build/check_z18_nearregular_columns --near-regular --list <"$log.corners" >"$log.strips" 2>"$log.strip-log"
    build/check_z18_nearregular_columns --near-regular --list --capacities <"$log.corners" >"$log.cross-strips" 2>"$log.cross-strip-log"
    strips=$(python3 verifiers/z18_strip_compare.py "$log.strips" "$log.cross-strips")
  else
    build/check_z18_nearregular_strip --near-regular --list --reorder <"$log.corners" >"$log.strips" 2>"$log.strip-log"
    build/check_z18_nearregular_columns --near-regular --list <"$log.corners" >"$log.cross-strips" 2>"$log.cross-strip-log"
    strips=$(python3 verifiers/z18_strip_compare.py "$log.strips" "$log.cross-strips")
  fi
  awk 'NR==FNR { c[FNR-1]=$0; next } { i=$1; $1=""; print c[i] $0 }' "$log.corners" "$log.strips" >"$log.in"
  if [[ "$mode" == -least ]]; then
    build/z18_nearregular_anchor <"$log.in" >"$log.least-in" 2>"$log.anchors"
    test "$(cut -f1 "$log.anchors")" -eq "$strips"
    strips=$(cut -f2 "$log.anchors")
    mv "$log.least-in" "$log.in"
  fi
  build/z18_nearregular_finish --197-last <"$log.in" >"$log.word" 2>"$log.finish"
  if test -s "$log.word"; then
    python3 verifiers/z18_4.py --min-weight 197 "$log.word"
    build/check_z18_4 --min-weight 197 "$log.word"
    exit 0
  fi
  build/check_z18_nearregular_finish --197 <"$log.in" >"$log.cross-finish"
  test "$(wc -l <"$log.finish")" -eq "$strips"
  test "$(wc -l <"$log.cross-finish")" -eq "$strips"
  printf '%s\t%s\t%s\t%s\n' "$weight" "$a" "$b" "$strips"
done
