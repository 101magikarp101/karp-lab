#!/bin/bash
# Assemble all 296 completed pure-Lean shards from experiments/z18/pure-shards/
# and compile Width10.olean, Verified.olean, and Exact.olean.
set -euo pipefail

STORE="experiments/z18/pure-shards"
export LEAN_PATH="$PWD/build/pure"

source_manifest() {
  cat lean-toolchain
  shasum -a 256 \
    lean/z18/{Z18,Z18Eq196,Small,Rect,RectSearch,RectSound,Pack,PackSound,Canon,CanonSound,Certified10,Fast10Sound,Bridge,Width9,Width10,Extend,ExtendSound,Eleven,ElevenSound,Projected,ProjectedSound,Pruned,Pool,PoolSound,Run10,Run11,NinePruned,Reduction,Generate,Exact}.lean \
    lean/z18/shards10/*.lean \
    lean/z18/{replay,eleven,parts,verify}.sh
}

if ! lean --version | grep -q "4\.24\.0"; then
  echo "ERROR: Expected Lean 4.24.0, got: $(lean --version)" >&2
  exit 1
fi

mkdir -p "$LEAN_PATH/parts" "$LEAN_PATH/shards10"
source_manifest > "$LEAN_PATH/source_manifest.new"
if [[ ! -f "$STORE/MANIFEST.sha256" ]] || ! cmp -s "$LEAN_PATH/source_manifest.new" "$STORE/MANIFEST.sha256"; then
  echo "ERROR: Local Lean sources do not match $STORE/MANIFEST.sha256." >&2
  exit 1
fi

# Check coverage of all 40 Width-10 + 256 Width-11 shards
missing=()
for f in lean/z18/shards10/*.lean; do
  m=$(basename "$f" .lean)
  if [[ ! -s "$STORE/$m.olean.gz" && ! -s "$LEAN_PATH/shards10/$m.olean" ]]; then
    missing+=("$m")
  fi
done
for d in 7 8; do
  for ((i=0; i<128; ++i)); do
    m="Part${d}_$i"
    if [[ ! -s "$STORE/$m.olean.gz" && ! -s "$LEAN_PATH/parts/$m.olean" ]]; then
      missing+=("$m")
    fi
  done
done

if [[ ${#missing[@]} -gt 0 ]]; then
  echo "Missing ${#missing[@]} shards (cannot finalize yet):"
  echo "  ${missing[*]:0:20}$([[ ${#missing[@]} -gt 20 ]] && echo ' ...')"
  exit 1
fi

# Build shared base modules if needed
if [[ ! -s "$LEAN_PATH/Reduction.olean" ]]; then
  bash lean/z18/replay.sh base
  bash lean/z18/eleven.sh
fi

# Unpack any shards from $STORE not already in build/pure
for f in "$STORE"/W10_*.olean.gz; do
  m=$(basename "$f" .olean.gz)
  if [[ ! -s "$LEAN_PATH/shards10/$m.olean" ]]; then
    gzip -dc "$f" > "$LEAN_PATH/shards10/$m.olean"
  fi
done
for f in "$STORE"/Part*.olean.gz; do
  m=$(basename "$f" .olean.gz)
  if [[ ! -s "$LEAN_PATH/parts/$m.olean" ]]; then
    gzip -dc "$f" > "$LEAN_PATH/parts/$m.olean"
  fi
done

lean --run lean/z18/Generate.lean "$LEAN_PATH/parts" 128
lean --root=lean/z18 -o "$LEAN_PATH/Width10.olean" lean/z18/Width10.lean
root="$LEAN_PATH"
export LEAN_PATH="$root/parts:$root"
lean --root="$root/parts" -o "$root/parts/Verified.olean" "$root/parts/Verified.lean"
lean --root=lean/z18 -o "$root/Exact.olean" lean/z18/Exact.lean
echo "SUCCESS: Exact.olean verified!"
