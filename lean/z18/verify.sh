#!/bin/bash
# From the repository root. Fresh verification is the default.
set -eu
export LEAN_PATH="$PWD/build/pure"
mkdir -p "$LEAN_PATH"
# Reuse expensive native_decide modules only with byte-identical inputs.
manifest() {
  lean --version
  shasum -a 256 lean/z18/{Z18,Z18Eq196,Small,Rect,RectSearch,RectSound,Pack,PackSound,Canon,CanonSound,Certified10,Fast10Sound,Bridge,Width9,Width10,Extend,ExtendSound,Eleven,ElevenSound,Projected,ProjectedSound,Pruned,Pool,PoolSound,Run10,Run11,NinePruned,Reduction,Generate,Exact}.lean lean/z18/{replay,eleven,verify}.sh
}
manifest >"$LEAN_PATH/inputs.new"
if [[ ${1:-} == resume ]]; then
  cmp "$LEAN_PATH/inputs.new" "$LEAN_PATH/inputs"
else
  if [[ -f "$LEAN_PATH/inputs" ]] && ! cmp -s "$LEAN_PATH/inputs.new" "$LEAN_PATH/inputs"; then
    mv "$LEAN_PATH" "$LEAN_PATH.previous.$(date +%s).$$"
    mkdir -p "$LEAN_PATH"
    manifest >"$LEAN_PATH/inputs.new"
  fi
  mv "$LEAN_PATH/inputs.new" "$LEAN_PATH/inputs"
fi
if [[ ${1:-} == base ]]; then
  echo "Checking the shared Lean modules only. Use resume for the shard evaluations."
  bash lean/z18/replay.sh base
  bash lean/z18/eleven.sh
  exit 0
fi
if [[ ${1:-} != resume || ! -s "$LEAN_PATH/Reduction.olean" ]]; then
  bash lean/z18/replay.sh base
  bash lean/z18/eleven.sh
fi
mkdir -p "$LEAN_PATH/shards10" "$LEAN_PATH/parts"
lean --run lean/z18/Generate.lean shards10 "$LEAN_PATH/shards10"
lean --run lean/z18/Generate.lean "$LEAN_PATH/parts" 128
run_one() {
  local m=$1 modroot="$LEAN_PATH/parts" root="$LEAN_PATH" lib=libPool.so src="$LEAN_PATH/parts" dest="$LEAN_PATH/parts"
  if [[ $m == W10_* ]]; then
    modroot="$root"
    src="$root/shards10"
    dest="$root/shards10"
    lib=libCertified10.so
  fi
  echo "start $m $(date +%s)"
  lean -s65536 -j1 --root="$modroot" --plugin="$root/$lib" -o "$dest/$m.olean" "$src/$m.lean" >"$dest/$m.log" 2>&1 || { tail "$dest/$m.log"; return 1; }
  echo "pass $m $(date +%s)"
}
export -f run_one
{
  for f in "$LEAN_PATH"/shards10/W10_*.lean; do
    m=$(basename "$f" .lean)
    if [[ ${1:-} != resume || ! -s "$LEAN_PATH/shards10/$m.olean" ]]; then echo "$m"; fi
  done
  # Launch heaviest known Width-11 shards first to eliminate straggler tail.
  for m in Part7_1 Part7_114 Part7_88 Part7_95 Part7_111 Part7_127 Part7_120 Part7_103 Part7_110 Part7_106 Part8_127; do
    if [[ ${1:-} != resume || ! -s "$LEAN_PATH/parts/$m.olean" ]]; then echo "$m"; fi
  done
  for ((i=0; i<128; ++i)); do
    for d in 7 8; do
      m=Part${d}_$i
      case "$m" in
        Part7_1|Part7_114|Part7_88|Part7_95|Part7_111|Part7_127|Part7_120|Part7_103|Part7_110|Part7_106|Part8_127) continue ;;
      esac
      if [[ ${1:-} != resume || ! -s "$LEAN_PATH/parts/$m.olean" ]]; then echo "$m"; fi
    done
  done
} | xargs -n1 -P "${JOBS:-10}" bash -ec 'run_one "$1"' _
lean --root=lean/z18 -o "$LEAN_PATH/Width10.olean" lean/z18/Width10.lean
root=$LEAN_PATH
export LEAN_PATH="$root/parts:$root"
lean --root="$root/parts" -o "$root/parts/Verified.olean" "$root/parts/Verified.lean"
lean --root=lean/z18 -o "$root/Exact.olean" lean/z18/Exact.lean
