#!/bin/bash
# From the repository root. Fresh verification is the default.
set -eu
export LEAN_PATH="$PWD/build/pure"
mkdir -p "$LEAN_PATH"
# Reuse expensive native_decide modules only with byte-identical inputs.
manifest() {
  lean --version
  shasum -a 256 lean/z18/{Z18,Z18Eq196,Small,Rect,RectSearch,RectSound,Pack,PackSound,Canon,CanonSound,Certified10,Fast10Sound,Bridge,Width9,Width10,Extend,ExtendSound,Eleven,ElevenSound,Projected,ProjectedSound,Pruned,Pool,PoolSound,Run10,Run11,NinePruned,Reduction,Generate,Exact}.lean lean/z18/shards10/*.lean lean/z18/{replay,eleven,parts,verify}.sh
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
bash lean/z18/replay.sh "${1:-}"
bash lean/z18/eleven.sh
bash lean/z18/parts.sh "${1:-}"
export LEAN_PATH="$LEAN_PATH/parts:$LEAN_PATH"
lean --root=lean/z18 -o build/pure/Exact.olean lean/z18/Exact.lean
