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
compile ElevenSound
leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$LEAN_PATH/libEleven.so" "$LEAN_PATH"/{Pack,RectSearch,Extend,Eleven}.c
for d in 11 10; do compile Run$d --plugin="$LEAN_PATH/libEleven.so"; done
compile Reduction
if [[ ${1:-} == nine ]]; then compile Run9 --plugin="$LEAN_PATH/libEleven.so"; fi
