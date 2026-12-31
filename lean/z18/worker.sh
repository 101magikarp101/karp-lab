#!/bin/bash
# Distributed pure-Lean shard worker for z(18,18;4,4) = 196.
# Usage: bash lean/z18/worker.sh <worker_id> <num_workers>
#   worker_id   : 0-based index (0 .. num_workers-1)
#   num_workers : total parallel conversations / machines
# Env options:
#   JOBS        : parallel Lean processes on this host (default: ncpu - 1, min 1)
#   PUSH        : 1 to auto-commit & push each completed shard to origin work (default: 1)
#   BRANCH      : git branch to sync with (default: work)
set -euo pipefail

if [[ $# -lt 2 ]]; then
  echo "Usage: bash lean/z18/worker.sh <worker_id> <num_workers>" >&2
  exit 1
fi

WORKER_ID=$1
NUM_WORKERS=$2
PUSH=${PUSH:-1}
BRANCH=${BRANCH:-work}
STORE="experiments/z18/pure-shards"
export LEAN_PATH="$PWD/build/pure"

if [[ -z "${JOBS:-}" ]]; then
  if command -v sysctl >/dev/null 2>&1; then
    NCPU=$(sysctl -n hw.ncpu 2>/dev/null || echo 4)
  else
    NCPU=$(nproc 2>/dev/null || echo 4)
  fi
  JOBS=$(( NCPU > 1 ? NCPU - 1 : 1 ))
fi

source_manifest() {
  cat lean-toolchain
  shasum -a 256 \
    lean/z18/{Z18,Z18Eq196,Small,Rect,RectSearch,RectSound,Pack,PackSound,Canon,CanonSound,Certified10,Fast10Sound,Bridge,Width9,Width10,Extend,ExtendSound,Eleven,ElevenSound,Projected,ProjectedSound,Pruned,Pool,PoolSound,Run10,Run11,NinePruned,Reduction,Generate,Exact}.lean \
    lean/z18/shards10/*.lean \
    lean/z18/{replay,eleven,parts,verify}.sh
}

# Verify Lean 4.24.0
if ! lean --version | grep -q "4\.24\.0"; then
  echo "ERROR: Expected Lean 4.24.0, got: $(lean --version)" >&2
  exit 1
fi

mkdir -p "$LEAN_PATH/parts" "$LEAN_PATH/shards10" "$STORE"

# Verify source manifest matches the shared store
source_manifest > "$LEAN_PATH/source_manifest.new"
if [[ -f "$STORE/MANIFEST.sha256" ]]; then
  if ! cmp -s "$LEAN_PATH/source_manifest.new" "$STORE/MANIFEST.sha256"; then
    echo "ERROR: Local Lean sources do not match $STORE/MANIFEST.sha256. Pull latest $BRANCH first." >&2
    exit 1
  fi
else
  cp "$LEAN_PATH/source_manifest.new" "$STORE/MANIFEST.sha256"
fi

# Build shared base modules & libPool.so if not already present
if [[ ! -s "$LEAN_PATH/Reduction.olean" || ! -s "$LEAN_PATH/libPool.so" ]]; then
  echo "[worker $WORKER_ID/$NUM_WORKERS] Building shared Lean base modules..."
  bash lean/z18/replay.sh base
  bash lean/z18/eleven.sh
fi

# Generate shard .lean files
lean --run lean/z18/Generate.lean "$LEAN_PATH/parts" 128

# Sync latest completed shards from git if PUSH=1
if [[ "$PUSH" == "1" ]]; then
  git pull --rebase origin "$BRANCH" || true
fi

# Build list of shards assigned to this worker using static index (i % NUM_WORKERS == WORKER_ID)
# so workers stay 100% disjoint regardless of start time or concurrent pushes.
ASSIGNED=()
for ((i=0; i<128; ++i)); do
  (( i % NUM_WORKERS == WORKER_ID )) || continue
  m="Part7_$i"
  if [[ ! -s "$STORE/$m.olean.gz" && ! -s "$LEAN_PATH/parts/$m.olean" ]]; then
    ASSIGNED+=("$m")
  fi
done

for ((i=0; i<128; ++i)); do
  (( i % NUM_WORKERS == WORKER_ID )) || continue
  m="Part8_$i"
  if [[ ! -s "$STORE/$m.olean.gz" && ! -s "$LEAN_PATH/parts/$m.olean" ]]; then
    ASSIGNED+=("$m")
  fi
done

# Also check if any W10 shards are missing (normally all 40 are already in $STORE)
for ((i=0; i<40; ++i)); do
  (( i % NUM_WORKERS == WORKER_ID )) || continue
  m="W10_103_$i"
  if [[ ! -s "$STORE/$m.olean.gz" && ! -s "$LEAN_PATH/shards10/$m.olean" ]]; then
    ASSIGNED+=("$m")
  fi
done

echo "[worker $WORKER_ID/$NUM_WORKERS] Assigned ${#ASSIGNED[@]} remaining shards (JOBS=$JOBS, PUSH=$PUSH)"
if [[ ${#ASSIGNED[@]} -eq 0 ]]; then
  echo "[worker $WORKER_ID/$NUM_WORKERS] Nothing left to do! Run: bash lean/z18/finalize.sh"
  exit 0
fi
echo "[worker $WORKER_ID/$NUM_WORKERS] Shards: ${ASSIGNED[*]}"

export WORKER_ID NUM_WORKERS PUSH BRANCH STORE LEAN_PATH

push_shard() {
  local m=$1 olean=$2
  gzip -9 -c "$olean" > "$STORE/$m.olean.gz"
  if [[ "$PUSH" != "1" ]]; then
    return 0
  fi
  local lockdir="$LEAN_PATH/.git-push.lock"
  while ! mkdir "$lockdir" 2>/dev/null; do
    sleep 1
  done
  trap 'rmdir "$lockdir" 2>/dev/null || true' RETURN
  git add "$STORE/$m.olean.gz"
  if ! git diff --cached --quiet; then
    git commit -m "z18 pure-lean: pass $m (worker $WORKER_ID/$NUM_WORKERS)" >/dev/null
    local ok=0
    for attempt in 1 2 3 4 5 6; do
      if git pull --rebase origin "$BRANCH" >/dev/null 2>&1 && git push origin "$BRANCH" >/dev/null 2>&1; then
        ok=1
        break
      fi
      sleep $((attempt + RANDOM % 3))
    done
    if [[ $ok -eq 1 ]]; then
      echo "pushed $m $(date +%s)"
    else
      echo "WARN: failed to push $m after retries (committed locally)" >&2
    fi
  fi
}
export -f push_shard

run_worker_shard() {
  local m=$1
  local modroot="$LEAN_PATH/parts" lib=libPool.so src="$LEAN_PATH/parts" dest="$LEAN_PATH/parts"
  if [[ $m == W10_* ]]; then
    modroot=lean/z18
    src=lean/z18/shards10
    dest="$LEAN_PATH/shards10"
    lib=libCertified10.so
  fi
  if [[ -s "$STORE/$m.olean.gz" ]]; then
    echo "skip $m (already in store)"
    return 0
  fi
  echo "start $m $(date +%s)"
  lean -s65536 -j1 --root="$modroot" --plugin="$LEAN_PATH/$lib" -o "$dest/$m.olean" "$src/$m.lean" >"$dest/$m.log" 2>&1 || {
    echo "FAIL $m" >&2
    tail -n 20 "$dest/$m.log" >&2
    return 1
  }
  echo "pass $m $(date +%s)"
  push_shard "$m" "$dest/$m.olean"
}
export -f run_worker_shard

printf '%s\n' "${ASSIGNED[@]}" | xargs -n1 -P "$JOBS" bash -ec 'run_worker_shard "$1"' _

echo "[worker $WORKER_ID/$NUM_WORKERS] ALL ASSIGNED SHARDS COMPLETE!"
