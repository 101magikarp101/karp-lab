# Order-207 Multi-Conversation Search Plan — SOLVED ($M(16)=209$)

**STATUS: SOLVED** on 2026-12-27 at 17:19 UTC by worker slot `8000`
(`seed=8018`, `trials=40035`, `batch_size=512`, `--rare`). Verified by
`verifiers/sums.py`, `build/differences`, and Lean 4.24.0, and promoted
to [records/cyclic16.tsv](../records/cyclic16.tsv). **Do not launch new
order-207 search workers.**

**Lead conversation:** slot `5000` (4-vCPU AVX2 Xeon).  
**Target:** find a 16-colour Sidon partition of $\mathbb Z/207$ via batched reflection (`build/reflect207`), which together with the verified size bound at 209 and the saved 208 certificate establishes $M(16)=209$.

## Coordination protocol (zero merge conflicts)

1. **Pull latest `origin work` first:**
   ```sh
   git pull --ff-only origin work
   ```
   If `queue/SOLVED_207.tsv` exists, **STOP** — order 207 is already solved.

2. **Claim the lowest free slot atomically via Git:**
   Slots are 1,000-seed blocks starting at `5000` (`5000`, `6000`, `7000`, `8000`, `9000`, `10000`, …).
   Run the atomic claim helper (handles concurrent push races automatically):
   ```sh
   SLOT=$(bash experiments/claim_slot.sh)
   echo "Claimed slot: $SLOT"
   ```
   If it prints `SOLVED`, stop immediately — `queue/SOLVED_207.tsv` already exists.

3. **Build and verify locally:**
   ```sh
   make library207 build/reflect207 build/differences
   sha256sum build/207.txt
   # Expected: 82b30f76bb702b2345c75359fe4b7d66487eb06b6fa2b618673230ae0af6eddb
   ```

4. **Run the self-contained auto-pushing worker loop as a daemon (`IsDaemon: true`)** so it never hits the 10-minute non-daemon command timeout and burns zero tokens between blocks:
   ```sh
   bash experiments/worker207.sh <BASE> 150000 24
   ```
   - Runs **150,000 trials per core** per block (~10 min on 4 AVX2 vCPUs = **600,000 trials/block**; ~5 min on 2 AVX-512 cores = 300,000 trials/block), for **12 blocks** (~2 hours total, ~7.2M trials per 4-vCPU VM).
   - Automatically uses `--rare` on AVX-512+GFNI hosts and omits `--rare` on AVX2 hosts where ordinary mode is faster.
   - Mixes ordinary (`BASE + 0..99`, `BASE + 300..599`) and `--short-centre` (`BASE + 200..299`, `BASE + 600..799`), automatically skipping any seed already logged in `experiments/reflect207.jsonl` or `experiments/workers/slot-*.jsonl`.
   - Appends completed JSON summaries **only** to its own shard `experiments/workers/slot-<BASE>.jsonl` and pushes to `origin work` after **every block** (~10 min). Because each worker owns its own shard file, rebasing and pushing never merge-conflicts.
   - Before every block, fetches `origin work` and stops immediately if `queue/SOLVED_207.tsv` appears.

5. **If ANY worker finds a solution:**
   `experiments/worker207.sh` automatically kills sibling local workers, runs both independent verifiers (`verifiers/sums.py` and `build/differences`), writes **`queue/SOLVED_207.tsv`**, commits, and pushes immediately to `origin work`. The finding worker should then notify the user; the lead will promote the verified certificate into `records/cyclic16.tsv`, update tests, `make verify16`, and Lean.

6. **Notes back to the lead:**
   Write any optional status note, benchmark, or bug report to your own file `queue/notes/slot-<BASE>.md` and push to `origin work`. Never edit `RESULTS.md`, `NEXT_STEPS.md`, `JOURNAL.md`, or `experiments/reflect207.jsonl` from a worker slot — the lead consolidates `experiments/workers/slot-*.jsonl` into those files periodically via `python3 experiments/consolidate207.py`.

## Seed block table

| Slot | Range | Owner | Notes |
|---:|---|---|---|
| `3000` | `3000–3299` | Reserved | Earlier campaign |
| `4000` | `4000–4299` | Reserved | Earlier 2-CPU EPYC campaign |
| `5000` | `5000–5999` | Lead (this 4-vCPU AVX2 VM) | `5000–5033`, `5100–5101`, `5200–5211` already logged |
| `6000` | `6000–6999` | Worker 2 | Claim via `queue/claims/slot-6000.txt` |
| `7000` | `7000–7999` | Worker 3 | Claim via `queue/claims/slot-7000.txt` |
| `8000` | `8000–8999` | Worker 4 | Claim via `queue/claims/slot-8000.txt` |
| `9000`+ | `9000–9999`, … | Workers 5+ | Claim next multiple of 1000 |
