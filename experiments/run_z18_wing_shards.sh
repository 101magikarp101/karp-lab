#!/usr/bin/env bash
# Run from the repository root with the weight-43 wing table and core solvers built.
set -euo pipefail
if (( $# != 2 )) || [[ ! "$1" =~ ^(0|[1-9][0-9]*)$ || ! "$2" =~ ^[1-9][0-9]*$ ]] ||
   (( $1 >= $2 || $2 > 9424 )); then
    echo "usage: run_z18_wing_shards.sh begin end" >&2
    exit 2
fi

wings=build/edge65-wings-complete.tsv
digest=e8f7d6ef75fc4c45e70243e390a15fff661be9e6277a542f875474a8a65311be
printf '%s  %s\n' "$digest" "$wings" | sha256sum --check --status
mkdir -p runs/z18
for ((a=$1; a<$2; a+=64)); do
    b=$((a+64))
    if ((b>$2)); then b=$2; fi
    out="runs/z18/edge65-${a}-${b}"
    sed -n "$((a+1)),${b}p" "$wings" >"$out.wings"
    test "$(wc -l <"$out.wings")" -eq "$((b-a))"
    build/z18_load119_wing --list <"$out.wings" >"$out.strips" 2>"$out.log"
    test "$(wc -l <"$out.log")" -eq "$((b-a))"
    test "$(awk '{n+=$3} END {print n+0}' "$out.log")" -eq "$(wc -l <"$out.strips")"
    python3 verifiers/z18_load119_extract_corners.py <"$out.strips" >"$out.corners"
    build/check_z18_load119_wing_finish <"$out.corners" >"$out.finish"
    test "$(wc -l <"$out.finish")" -eq "$(wc -l <"$out.corners")"
    if awk '$3 {found=1} END {exit !found}' "$out.finish"; then
        build/check_z18_load119_wing_finish --list-cores <"$out.corners" \
            >"$out.cores" 2>"$out.core.log"
        build/z18_119_d4 8 1 0 1 --corner 11 <"$out.corners" >"$out.A"
        if awk '$4 {found=1} END {exit !found}' "$out.A"; then
            echo "Surviving packing in $out" >&2
            exit 3
        fi
        diff -u <(awk '{print $1,$2}' "$out.A") <(awk '{print $1,$3}' "$out.core.log")
        build/check_z18_119_d4_B --cores <"$out.cores" >"$out.B"
        test "$(wc -l <"$out.B")" -eq "$(wc -l <"$out.cores")"
    fi
    printf '%s\t%s\t%s\t%s\n' "$a" "$b" "$(wc -l <"$out.strips")" "$(wc -l <"$out.corners")"
done
