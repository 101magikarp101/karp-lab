#!/usr/bin/env bash
# Cross-check completed --columns-only shard receipts with quadruple capacities.
set -euo pipefail
if (( $# == 0 )); then
  echo "usage: crosscheck_z18_nearregular_shards.sh receipt-log..." >&2
  exit 2
fi
for receipts in "$@"; do
  while IFS=$'\t' read -r w a b strips; do
    if [[ ! "$w" =~ ^[0-9]+$ || ! "$a" =~ ^[0-9]+$ ||
          ! "$b" =~ ^[0-9]+$ || ! "$strips" =~ ^[0-9]+$ ]]; then continue; fi
    shard="runs/z18/nearregular-columns-${w}-${a}-${b}"
    if [[ -f "$shard.capacity-ok" ]] && sha256sum --check --status "$shard.capacity-ok" 2>/dev/null; then
      continue
    fi
    build/check_z18_nearregular_columns --near-regular --list --capacities \
      <"$shard.corners" >"$shard.capacity-strips" 2>"$shard.capacity-log"
    test "$(wc -l <"$shard.capacity-log")" -eq "$((b-a))"
    test "$(python3 verifiers/z18_strip_compare.py "$shard.strips" "$shard.capacity-strips")" -eq "$strips"
    sha256sum "$shard.corners" "$shard.strips" >"$shard.capacity-ok"
    printf '%s\t%s\t%s\t%s\n' "$w" "$a" "$b" "$strips"
  done <"$receipts"
done
