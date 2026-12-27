#!/usr/bin/env bash
# Conflict-free multi-block runner for order-207 reflection search.
# Usage: bash experiments/worker207.sh <slot_base> [trials_per_worker=150000] [num_blocks=12]
#
# Each worker appends ONLY to experiments/workers/slot-<slot_base>.jsonl so
# concurrent conversations pushing to `origin work` never merge-conflict.
# Stops automatically if queue/SOLVED_207.tsv appears locally or on origin/work.

set -euo pipefail

if [[ $# -lt 1 ]]; then
  echo "Usage: $0 <slot_base> [trials_per_worker=150000] [num_blocks=12]" >&2
  exit 1
fi

SLOT="$1"
TRIALS="${2:-150000}"
BLOCKS="${3:-12}"
BATCH=512
SHARD="experiments/workers/slot-${SLOT}.jsonl"
BIN="${REFLECT207_BIN:-build/reflect207}"

if ! [[ "$SLOT" =~ ^[0-9]+$ ]] || (( SLOT < 5000 || SLOT % 1000 != 0 )); then
  echo "slot_base must be a multiple of 1000 >= 5000 (got $SLOT)" >&2
  exit 1
fi

if [[ ! -x "$BIN" ]] || [[ ! -f build/207.txt ]] || [[ ! -x build/differences ]]; then
  echo "Missing binaries or build/207.txt; run: make library207 build/reflect207 build/differences" >&2
  exit 1
fi

NCPUS=$(nproc)
WORKERS=$NCPUS
if (( WORKERS > 4 )); then WORKERS=4; fi
if (( WORKERS < 1 )); then WORKERS=1; fi

# Use --rare on AVX-512+VBMI/GFNI CPUs where hardware rare_pivot is faster;
# on AVX2-only CPUs ordinary mode is faster.
EXTRA_FLAGS=()
if grep -q -m1 'avx512vbmi' /proc/cpuinfo 2>/dev/null && grep -q -m1 'gfni' /proc/cpuinfo 2>/dev/null; then
  EXTRA_FLAGS+=(--rare)
fi

mkdir -p runs/207 experiments/workers queue/claims .cache
exec 9>".cache/worker-${SLOT}.lock"
if ! flock -n 9; then
  echo "[slot $SLOT] another worker207.sh instance is already running for this slot; exiting." >&2
  exit 1
fi

git_sync() {
  local tries=0
  while (( tries < 6 )); do
    git fetch origin work >/dev/null 2>&1 || true
    if git merge --ff-only origin/work >/dev/null 2>&1; then
      return 0
    fi
    if git pull --rebase --autostash origin work >/dev/null 2>&1; then
      return 0
    fi
    git rebase --abort >/dev/null 2>&1 || true
    tries=$((tries + 1))
    sleep $((tries * 2))
  done
  echo "WARNING: git_sync failed after retries" >&2
  return 1
}

git_push_shard() {
  local msg="$1"
  shift
  local files=("$@")
  git add "${files[@]}"
  git commit -m "$msg" >/dev/null
  local tries=0
  while (( tries < 8 )); do
    if git push origin work >/dev/null 2>&1; then
      return 0
    fi
    git pull --rebase origin work >/dev/null 2>&1 || {
      git rebase --abort >/dev/null 2>&1 || true
      echo "ERROR: rebase failed during push" >&2
      return 1
    }
    tries=$((tries + 1))
    sleep $((tries * 2))
  done
  echo "ERROR: git push failed after retries" >&2
  return 1
}

pick_seeds() {
  local base="$1"
  local need_ord="$2"
  local need_short="$3"
  python3 - "$base" "$need_ord" "$need_short" <<'PY'
import glob, json, os, sys

base = int(sys.argv[1])
need_ord = int(sys.argv[2])
need_short = int(sys.argv[3])

used = set()
files = ["experiments/reflect207.jsonl"] + sorted(glob.glob("experiments/workers/slot-*.jsonl"))
for path in files:
    if not os.path.exists(path):
        continue
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            if "seed" in r:
                used.add(int(r["seed"]))
            elif "first_seed" in r and "last_seed" in r:
                used.update(range(int(r["first_seed"]), int(r["last_seed"]) + 1))

# Also skip any existing local non-empty json file in runs/207
for p in glob.glob("runs/207/*.json"):
    stem = os.path.splitext(os.path.basename(p))[0]
    if stem.isdigit() and os.path.getsize(p) > 0:
        used.add(int(stem))

ord_pool = list(range(base, base + 100)) + list(range(base + 300, base + 600))
short_pool = list(range(base + 200, base + 300)) + list(range(base + 600, base + 800))

ord_pick = [s for s in ord_pool if s not in used][:need_ord]
short_pick = [s for s in short_pool if s not in used][:need_short]
if len(ord_pick) < need_ord or len(short_pick) < need_short:
    sys.exit("Not enough unused seeds remaining in slot " + str(base))
print(" ".join(map(str, ord_pick)) + " | " + " ".join(map(str, short_pick)))
PY
}

echo "[slot $SLOT] starting: bin=$BIN workers=$WORKERS trials/worker=$TRIALS blocks=$BLOCKS extra=(${EXTRA_FLAGS[*]:-none})"

for (( blk = 1; blk <= BLOCKS; ++blk )); do
  git_sync || true
  if [[ -f queue/SOLVED_207.tsv ]]; then
    echo "[slot $SLOT] queue/SOLVED_207.tsv detected before block $blk. Stopping cleanly."
    exit 0
  fi

  if (( WORKERS >= 4 )); then
    N_ORD=$((WORKERS - 1))
    N_SHORT=1
  elif (( WORKERS == 2 )); then
    N_ORD=1
    N_SHORT=1
  else
    N_ORD=1
    N_SHORT=0
  fi

  PICKED=$(pick_seeds "$SLOT" "$N_ORD" "$N_SHORT")
  ORD_SEEDS_STR="${PICKED%% | *}"
  SHORT_SEEDS_STR="${PICKED##* | }"
  read -r -a ORD_SEEDS <<< "$ORD_SEEDS_STR"
  read -r -a SHORT_SEEDS <<< "$SHORT_SEEDS_STR"
  ALL_SEEDS=("${ORD_SEEDS[@]}" "${SHORT_SEEDS[@]}")

  echo "[slot $SLOT] block $blk/$BLOCKS ($(date -u +%H:%M:%SZ)): ordinary=(${ORD_SEEDS[*]}) short=(${SHORT_SEEDS[*]:-none}) x $TRIALS"

  PIDS=()
  launch_worker() {
    local seed="$1"; shift
    (
      set -e
      ulimit -t 3600 -v 3000000 -f 8192
      out="runs/207/$seed"
      rm -f "$out.tsv" "$out.json"
      "$BIN" "$seed" "$TRIALS" "$BATCH" "$@" < build/207.txt > "$out.tsv" 2> "$out.json"
    ) &
    PIDS+=("$!")
  }

  for s in "${ORD_SEEDS[@]}"; do
    launch_worker "$s" "${EXTRA_FLAGS[@]}"
  done
  for s in "${SHORT_SEEDS[@]}"; do
    [[ -n "$s" ]] && launch_worker "$s" --short-centre "${EXTRA_FLAGS[@]}"
  done

  # Wait for all workers, polling lightly so a hit kills siblings immediately.
  HIT_SEED=""
  while true; do
    ALIVE=0
    for pid in "${PIDS[@]}"; do
      if kill -0 "$pid" 2>/dev/null; then
        ALIVE=1
      fi
    done
    for s in "${ALL_SEEDS[@]}"; do
      if [[ -s "runs/207/$s.tsv" ]]; then
        HIT_SEED="$s"
        break
      fi
    done
    if [[ -n "$HIT_SEED" ]]; then
      for pid in "${PIDS[@]}"; do
        kill "$pid" 2>/dev/null || true
      done
      wait "${PIDS[@]}" 2>/dev/null || true
      break
    fi
    if (( ALIVE == 0 )); then
      wait "${PIDS[@]}"
      break
    fi
    sleep 2
  done

  if [[ -n "$HIT_SEED" ]]; then
    echo "=== POTENTIAL SOLUTION FOUND AT SEED $HIT_SEED ==="
    python3 -O verifiers/sums.py "runs/207/$HIT_SEED.tsv"
    build/differences < "runs/207/$HIT_SEED.tsv"
    git_sync || true
    cp "runs/207/$HIT_SEED.tsv" queue/SOLVED_207.tsv
    if [[ -s "runs/207/$HIT_SEED.json" ]]; then
      cat "runs/207/$HIT_SEED.json" >> "$SHARD"
    fi
    git_push_shard "SOLVED order 207 at seed $HIT_SEED (slot $SLOT, verified by sums and differences)" queue/SOLVED_207.tsv "$SHARD"
    echo "SOLUTION FOUND, VERIFIED, AND PUSHED TO queue/SOLVED_207.tsv!"
    exit 0
  fi

  # Validate all JSON summaries before appending to shard.
  python3 - "$TRIALS" "${ALL_SEEDS[@]}" <<'PY'
import json, sys
expected = int(sys.argv[1])
for s in sys.argv[2:]:
    p = f"runs/207/{s}.json"
    with open(p) as f:
        r = json.loads(f.read().strip())
    assert r["seed"] == int(s), (p, r)
    assert r["trials"] == expected, (p, r)
    assert r["found"] is False, (p, r)
PY

  git_sync || true
  for s in "${ALL_SEEDS[@]}"; do
    cat "runs/207/$s.json" >> "$SHARD"
  done

  TOTAL_BLOCK=$(( ${#ALL_SEEDS[@]} * TRIALS ))
  SEED_LIST=$(IFS=,; echo "${ALL_SEEDS[*]}")
  git_push_shard "Slot $SLOT block $blk: +$TOTAL_BLOCK trials (seeds $SEED_LIST)" "$SHARD"

  CPU_INFO=$(python3 - "${ALL_SEEDS[@]}" <<'PY'
import json, sys
times = [json.loads(open(f"runs/207/{s}.json").read())["cpu_s"] for s in sys.argv[1:]]
print(f"cpu_s=[{', '.join(f'{t:.1f}' for t in times)}]")
PY
)
  echo "[slot $SLOT] block $blk/$BLOCKS pushed (+$TOTAL_BLOCK trials, $CPU_INFO)"
done

echo "[slot $SLOT] completed all $BLOCKS blocks cleanly."
