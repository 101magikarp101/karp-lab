#!/usr/bin/env python3
"""Audit and optionally consolidate worker shard logs into experiments/reflect207.jsonl.

Usage:
  python3 experiments/consolidate207.py                      # audit only
  python3 experiments/consolidate207.py --merge              # append new shard rows
  python3 experiments/consolidate207.py --merge --update-docs  # also update RESULTS.md, NEXT_STEPS.md, JOURNAL.md
"""

import argparse
from datetime import datetime, timezone
import glob
import json
import os
import re
import sys


def load_jsonl(path):
    rows = []
    if not os.path.exists(path):
        return rows
    with open(path) as f:
        for lineno, line in enumerate(f, 1):
            line = line.strip()
            if not line:
                continue
            try:
                rows.append((line, json.loads(line)))
            except json.JSONDecodeError as e:
                raise SystemExit(f"Bad JSON in {path}:{lineno}: {e}")
    return rows


def row_seeds(r):
    if "seed" in r:
        return [int(r["seed"])]
    if "first_seed" in r and "last_seed" in r:
        return list(range(int(r["first_seed"]), int(r["last_seed"]) + 1))
    return []


def update_docs(new_total, new_batched, per_shard_new):
    # Update RESULTS.md
    with open("RESULTS.md") as f:
        res = f.read()
    res2, n1 = re.subn(
        r"has logged [0-9,]+ trials without finding a partition\.",
        f"has logged {new_total:,} trials without finding a partition.",
        res,
        count=1,
    )
    if n1 != 1:
        raise SystemExit("Could not locate trial total in RESULTS.md")
    with open("RESULTS.md", "w") as f:
        f.write(res2)

    # Update NEXT_STEPS.md
    with open("NEXT_STEPS.md") as f:
        ns = f.read()
    ns2, n2 = re.subn(
        r"has recorded [0-9,]+ trials at batch size 512 without a solution\.",
        f"has recorded {new_total:,} trials at batch size 512 without a solution.",
        ns,
        count=1,
    )
    if n2 != 1:
        raise SystemExit("Could not locate trial total in NEXT_STEPS.md")
    with open("NEXT_STEPS.md", "w") as f:
        f.write(ns2)

    # Append concise dated UTC entry to JOURNAL.md
    now = datetime.now(timezone.utc)
    stamp = now.strftime("%Y-%m-%d · %H:%M UTC")
    lines = [
        f"\n## {stamp} · consolidated multi-worker reflection shards (+{new_batched:,} trials)\n\n",
        "Merged completed batch-512 runs from `experiments/workers/slot-*.jsonl` into\n",
        "[experiments/reflect207.jsonl](experiments/reflect207.jsonl), all negative:\n\n",
    ]
    for shard, runs_added, trials_added, min_s, max_s in per_shard_new:
        name = os.path.basename(shard)
        lines.append(
            f"- `{name}`: {runs_added} runs, +{trials_added:,} trials (seeds {min_s}–{max_s}).\n"
        )
    lines.append(
        f"\nTotal logged batched trials: {new_total:,} (with possible overlap).\n"
    )
    with open("JOURNAL.md", "a") as f:
        f.writelines(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--merge", action="store_true",
                    help="Append unmerged worker shard rows into experiments/reflect207.jsonl")
    ap.add_argument("--update-docs", action="store_true",
                    help="With --merge, also update RESULTS.md, NEXT_STEPS.md, and JOURNAL.md")
    args = ap.parse_args()

    main_path = "experiments/reflect207.jsonl"
    main_rows = load_jsonl(main_path)
    seen_seeds = set()
    for _, r in main_rows:
        for s in row_seeds(r):
            seen_seeds.add(s)

    shards = sorted(glob.glob("experiments/workers/slot-*.jsonl"))
    new_lines = []
    per_shard = []
    per_shard_new = []
    dup_in_shards = []

    for shard in shards:
        srows = load_jsonl(shard)
        s_trials = 0
        s_new_trials = 0
        s_new_runs = 0
        s_new_seeds = []
        for raw, r in srows:
            s_trials += int(r["trials"])
            seeds = row_seeds(r)
            if all(s in seen_seeds for s in seeds):
                continue
            if any(s in seen_seeds for s in seeds):
                dup_in_shards.append((shard, seeds))
                continue
            for s in seeds:
                seen_seeds.add(s)
            new_lines.append((raw, r))
            s_new_trials += int(r["trials"])
            s_new_runs += 1
            s_new_seeds.extend(seeds)
        per_shard.append((shard, len(srows), s_trials, s_new_trials))
        if s_new_runs > 0:
            per_shard_new.append((shard, s_new_runs, s_new_trials, min(s_new_seeds), max(s_new_seeds)))

    if dup_in_shards:
        print(f"WARNING: partial seed overlaps skipped: {dup_in_shards}", file=sys.stderr)

    main_batched = sum(r["trials"] for _, r in main_rows if r.get("batch_size", 0) > 0)
    main_unbatched = sum(r["trials"] for _, r in main_rows if r.get("batch_size", 0) == 0)
    new_batched = sum(r["trials"] for _, r in new_lines if r.get("batch_size", 0) > 0)
    combined = main_batched + new_batched

    print(f"Main log ({main_path}): {main_batched:,} batched + {main_unbatched:,} unbatched ({len(main_rows)} entries)")
    for shard, cnt, tot, unm in per_shard:
        print(f"  {shard}: {cnt} runs, {tot:,} trials ({unm:,} unmerged)")
    print(f"Combined batched total: {combined:,} (+{new_batched:,} from shards)")

    if args.merge and new_lines:
        with open(main_path, "a") as f:
            for raw, _ in new_lines:
                f.write(raw + "\n")
        print(f"Merged {len(new_lines)} entries (+{new_batched:,} trials) into {main_path}.")
        if args.update_docs:
            update_docs(combined, new_batched, per_shard_new)
            print(f"Updated RESULTS.md, NEXT_STEPS.md, and JOURNAL.md to {combined:,}.")


if __name__ == "__main__":
    main()
