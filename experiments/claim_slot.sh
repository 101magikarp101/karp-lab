#!/usr/bin/env bash
# Atomically claim the lowest unclaimed 1,000-seed slot (>= 6000) via GitHub push.
# Prints the claimed slot number (e.g. 6000) on stdout.
set -euo pipefail

mkdir -p queue/claims

CPU_MODEL=$(grep -m1 'model name' /proc/cpuinfo 2>/dev/null | cut -d: -f2- | xargs || echo "unknown")
NCPUS=$(nproc 2>/dev/null || echo "?")
SIMD="scalar"
if grep -q -m1 'avx512vbmi' /proc/cpuinfo 2>/dev/null && grep -q -m1 'gfni' /proc/cpuinfo 2>/dev/null; then
  SIMD="AVX-512+VBMI+GFNI"
elif grep -q -m1 'avx512f' /proc/cpuinfo 2>/dev/null; then
  SIMD="AVX-512"
elif grep -q -m1 'avx2' /proc/cpuinfo 2>/dev/null && grep -q -m1 'bmi2' /proc/cpuinfo 2>/dev/null; then
  SIMD="AVX2+BMI2"
fi

for (( attempt = 1; attempt <= 20; ++attempt )); do
  git fetch origin work >/dev/null 2>&1
  git merge --ff-only origin/work >/dev/null 2>&1 || git pull --rebase origin work >/dev/null 2>&1
  if [[ -f queue/SOLVED_207.tsv ]]; then
    echo "SOLVED"
    exit 0
  fi
  SLOT=""
  for (( s = 6000; s <= 99000; s += 1000 )); do
    if [[ ! -f "queue/claims/slot-${s}.txt" ]]; then
      SLOT="$s"
      break
    fi
  done
  if [[ -z "$SLOT" ]]; then
    echo "No free slots remaining in 6000..99000" >&2
    exit 1
  fi
  CLAIM="queue/claims/slot-${SLOT}.txt"
  cat > "$CLAIM" <<EOF
slot: ${SLOT}
role: worker
claimed_utc: $(date -u +%Y-%m-%dT%H:%M:%SZ)
host: ${NCPUS}-vCPU ${CPU_MODEL} (${SIMD})
status: active
EOF
  git add "$CLAIM"
  git commit -m "Claim search slot ${SLOT}" >/dev/null
  if git push origin work >/dev/null 2>&1; then
    echo "$SLOT"
    exit 0
  fi
  # Another worker pushed concurrently; reset our claim commit and retry.
  git fetch origin work >/dev/null 2>&1 || true
  git reset --hard origin/work >/dev/null 2>&1
  sleep $(( (attempt % 3) + 1 ))
done

echo "Failed to claim a slot after 20 attempts" >&2
exit 1
