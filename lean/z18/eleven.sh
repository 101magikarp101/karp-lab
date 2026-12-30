#!/bin/bash
# After the common modules from replay.sh have been built.
set -eu
export LEAN_PATH="${LEAN_PATH:-$PWD/build/proof}"
compile() {
  local m=$1
  shift
  lean -j2 --root=lean/z18 -o "$LEAN_PATH/$m.olean" "$@" "lean/z18/$m.lean"
}
compile Extend -c "$LEAN_PATH/Extend.c"
compile Projected -c "$LEAN_PATH/Projected.c"
compile ProjectedSound
compile Eleven -c "$LEAN_PATH/Eleven.c"
compile ExtendSound
compile Pruned -c "$LEAN_PATH/Pruned.c"
compile CanonSound
compile Pool -c "$LEAN_PATH/Pool.c"
compile PoolSound
compile ElevenSound
leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$LEAN_PATH/libPruned.so" "$LEAN_PATH"/{Pack,RectSearch,Extend,Eleven,Z18,Z18Eq196,Small,Rect,Canon,Certified10,Projected,Pruned,Pool}.c
for d in 11 10; do compile Run$d --plugin="$LEAN_PATH/libPruned.so"; done
compile NinePruned --plugin="$LEAN_PATH/libPruned.so"
compile Reduction
