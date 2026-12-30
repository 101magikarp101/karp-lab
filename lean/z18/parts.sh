#!/bin/bash
set -eu
base=${LEAN_PATH:-$PWD/build/proof}
parts=$base/parts
mkdir -p "$parts"
export LEAN_PATH="$parts:$base"
export parts base
lean --run lean/z18/Generate.lean "$parts" 128
part() {
  local m=$1
  echo "start $m"
  lean -s65536 -j1 --root="$parts" --plugin="$base/libPool.so" -o "$parts/$m.olean" "$parts/$m.lean" >"$parts/$m.log" 2>&1 || { tail "$parts/$m.log"; return 1; }
  echo "pass $m"
}
export -f part
for ((i=0; i<128; ++i)); do
  for d in 7 8; do
    name=Part${d}_$i
    if [[ ${1:-} != resume || ! -f "$parts/$name.olean" ]]; then echo "$name"; fi
  done
done | xargs -n 1 -P "${JOBS:-8}" bash -ec 'part "$1"' _
lean --root="$parts" -o "$parts/Verified.olean" "$parts/Verified.lean"
