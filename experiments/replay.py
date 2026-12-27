"""Rebuild the affine libraries and reproduce one saved quotient search."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def replay(data, directory):
    n, size = data["n"], data["size"]
    cap = data["base_cap"]
    files = [directory / "long", directory / "short"]
    for index, count in enumerate(data["profile"]):
        if count:
            bound = data.get("short_cap", cap) if index else cap
            with files[index].open("w") as stream:
                subprocess.run(["build/modular", str(n), str(size - index), str(bound)],
                               stdout=stream, check=True)

    rows = sum(data["profile"])
    command = ["build/quotient", n, data["period"], rows, size, *files, cap,
               data["seed"], data["attempts"], data["nodes"] + 1, data.get("core", "-")]
    if data.get("anchored"):
        command.append("--anchor")
    proc = subprocess.run(list(map(str, command)), text=True, capture_output=True)
    if proc.returncode:
        raise SystemExit(proc.stderr)
    actual = json.loads(proc.stderr)
    for key in ("q", "profile", "eligible", "attempts", "nodes", "found"):
        if actual[key] != data[key]:
            raise SystemExit(f"Order {n}, {key}: got {actual[key]}, expected {data[key]}")
    return proc.stdout


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("orders", type=int, nargs="+")
    args = cli.parse_args()
    jobs = {}
    for name in ("cyclic15", "cyclic16"):
        words = {int(line.split()[1]): line for line in
                 Path(f"records/{name}.tsv").read_text().splitlines(keepends=True)}
        for line in Path(f"experiments/{name}.jsonl").read_text().splitlines():
            data = json.loads(line)
            jobs[data["n"]] = data, words[data["n"]]
    for n in args.orders:
        if n not in jobs:
            cli.error(f"no saved search for order {n}")
        data, expected = jobs[n]
        with TemporaryDirectory(dir="build") as tmp:
            if replay(data, Path(tmp)) != expected:
                raise SystemExit(f"Order {n} produced a different colouring")
        print(f"Reproduced the saved colouring at order {n}.", flush=True)


if __name__ == "__main__":
    main()
