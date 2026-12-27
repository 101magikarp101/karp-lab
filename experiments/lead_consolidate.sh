#!/usr/bin/env bash
# Periodic lead consolidation loop running inside an isolated clone (.cache/lead-sync)
# so it never contends with .git/index.lock of a local worker in the main checkout.
# Usage: bash experiments/lead_consolidate.sh [interval_seconds=1800]

set -euo pipefail

INTERVAL="${1:-1800}"
SYNC_DIR=".cache/lead-sync"
REMOTE_URL="$(git remote get-url origin)"
LOG_FILE=".cache/lead-consolidate.log"

mkdir -p .cache
if [[ ! -d "$SYNC_DIR/.git" ]]; then
  git clone --branch work "$REMOTE_URL" "$SYNC_DIR" >>"$LOG_FILE" 2>&1
fi

consolidate_once() {
  (
    cd "$SYNC_DIR"
    git fetch origin work >>"../lead-consolidate.log" 2>&1
    git reset --hard origin/work >>"../lead-consolidate.log" 2>&1

    if [[ -f queue/SOLVED_207.tsv ]]; then
      echo "[lead $(date -u +%H:%M:%SZ)] SOLVED_207.tsv DETECTED! Stopping consolidation loop." | tee -a "../lead-consolidate.log"
      exit 42
    fi

    OUT=$(python3 experiments/consolidate207.py --merge --update-docs)
    echo "[lead $(date -u +%H:%M:%SZ)] $OUT" | tee -a "../lead-consolidate.log"

    if git diff --quiet experiments/reflect207.jsonl RESULTS.md NEXT_STEPS.md JOURNAL.md; then
      return 0
    fi

    TOTAL=$(echo "$OUT" | grep -oE 'Combined batched total: [0-9,]+' | awk '{print $4}')
    ADDED=$(echo "$OUT" | grep -oE '\+[0-9,]+ from shards' | awk '{print $1}')
    git add experiments/reflect207.jsonl RESULTS.md NEXT_STEPS.md JOURNAL.md
    git commit -m "Consolidate worker shards (${ADDED} trials; ${TOTAL} batched total)" >/dev/null

    local tries=0
    while (( tries < 8 )); do
      if git push origin work >/dev/null 2>&1; then
        echo "[lead $(date -u +%H:%M:%SZ)] Pushed consolidation (${ADDED}; total ${TOTAL})." | tee -a "../lead-consolidate.log"
        return 0
      fi
      # Re-apply cleanly on top of latest origin/work if another worker pushed.
      git fetch origin work >/dev/null 2>&1 || true
      git reset --hard origin/work >/dev/null 2>&1
      OUT=$(python3 experiments/consolidate207.py --merge --update-docs)
      if git diff --quiet experiments/reflect207.jsonl RESULTS.md NEXT_STEPS.md JOURNAL.md; then
        return 0
      fi
      TOTAL=$(echo "$OUT" | grep -oE 'Combined batched total: [0-9,]+' | awk '{print $4}')
      ADDED=$(echo "$OUT" | grep -oE '\+[0-9,]+ from shards' | awk '{print $1}')
      git add experiments/reflect207.jsonl RESULTS.md NEXT_STEPS.md JOURNAL.md
      git commit -m "Consolidate worker shards (${ADDED} trials; ${TOTAL} batched total)" >/dev/null
      tries=$((tries + 1))
      sleep $((tries * 2))
    done
    echo "[lead $(date -u +%H:%M:%SZ)] WARNING: push failed after retries; will retry next cycle." | tee -a "../lead-consolidate.log"
  )
}

echo "[lead $(date -u +%H:%M:%SZ)] started 30-min consolidation daemon (interval=${INTERVAL}s, clone=${SYNC_DIR})" | tee -a "$LOG_FILE"

while true; do
  sleep "$INTERVAL"
  set +e
  consolidate_once
  RC=$?
  set -e
  if (( RC == 42 )); then
    exit 0
  fi
done
