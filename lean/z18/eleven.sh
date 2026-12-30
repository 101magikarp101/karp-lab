#!/bin/bash
# After the common modules from replay.sh have been built.
set -eu
export LEAN_PATH="$PWD/build/proof"
compile() {
  local m=$1
  shift
  lean -j2 --root=lean/z18 -o "$LEAN_PATH/$m.olean" "$@" "lean/z18/$m.lean"
}
compile Extend -c "$LEAN_PATH/Extend.c"
compile Eleven -c "$LEAN_PATH/Eleven.c"
compile ExtendSound
for m in Z18 Z18Eq196 Small Rect Canon Pruned; do compile "$m" -c "$LEAN_PATH/$m.c"; done
compile CanonSound
compile ElevenSound
leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$LEAN_PATH/libPruned.so" "$LEAN_PATH"/{Pack,RectSearch,Extend,Eleven,Z18,Z18Eq196,Small,Rect,Canon,Pruned}.c
for d in 11 10; do compile Run$d --plugin="$LEAN_PATH/libPruned.so"; done
compile Reduction
if [[ ${1:-} == nine ]]; then compile NinePruned --plugin="$LEAN_PATH/libPruned.so"; fi
