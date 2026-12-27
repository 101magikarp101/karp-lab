#!/usr/bin/env python3
"""Audit and optionally consolidate worker shard logs into experiments/reflect207.jsonl.

Usage:
  python3 experiments/consolidate207.py           # audit only (read-only)
  python3 experiments/consolidate207.py --merge   # append new shard rows to experiments/reflect207.jsonl
"""

import argparse
import glob
import json
import os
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--merge", action="store_true",
                    help="Append unmerged worker shard rows into experiments/reflect207.jsonl")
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
    dup_in_shards = []

    for shard in shards:
        srows = load_jsonl(shard)
        s_trials = 0
        s_new = 0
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
            s_new += int(r["trials"])
        per_shard.append((shard, len(srows), s_trials, s_new))

    if dup_in_shards:
        print(f"WARNING: partial seed overlaps skipped: {dup_in_shards}", file=sys.stderr)

    main_batched = sum(r["trials"] for _, r in main_rows if r.get("batch_size", 0) > 0)
    main_unbatched = sum(r["trials"] for _, r in main_rows if r.get("batch_size", 0) == 0)
    new_batched = sum(r["trials"] for _, r in new_lines if r.get("batch_size", 0) > 0)

    print(f"Main log ({main_path}): {main_batched:,} batched + {main_unbatched:,} unbatched ({len(main_rows)} entries)")
    for shard, cnt, tot, unm in per_shard:
        print(f"  {shard}: {cnt} runs, {tot:,} trials ({unm:,} unmerged)")
    print(f"Combined batched total: {main_batched + new_batched:,} (+{new_batched:,} from shards)")

    if args.merge and new_lines:
        with open(main_path, "a") as f:
            for raw, _ in new_lines:
                f.write(raw + "\n")
        print(f"Merged {len(new_lines)} entries (+{new_batched:,} trials) into {main_path}.")


if __name__ == "__main__":
    main()
