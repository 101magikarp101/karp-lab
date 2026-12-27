"""Reproduce saved searches and compare their outputs with the certificates."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def quotient(data, directory):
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
    return command, ("profile", "eligible", "attempts", "nodes")


def replay(data, directory):
    n = data["n"]
    source = None
    if data.get("method") == "develop":
        library = subprocess.run(["build/modular", str(n), "13", "0"],
                                 text=True, stdout=subprocess.PIPE, check=True)
        command = ["build/develop", n]
        counters = ("rows", "anchors", "tested")
        source = library.stdout
    elif data.get("method") == "reflection_tail":
        command = ["build/reflection_tail", data["core"]]
        counters = ("rows", "nodes")
    elif data.get("method") == "reflect207":
        subprocess.run(["python3", "experiments/library207.py"], check=True)
        command = ["build/reflect207", data["seed"], data["trials"], data["batch_size"]]
        if data.get("short_centres"):
            command.append("--short-centre")
        if data.get("dense"):
            command.append("--dense")
        if data.get("rare"):
            command.append("--rare")
        counters = ("seed", "trials", "eligible", "batch_size", "branches", "union_hits")
        source = Path("build/207.txt").read_text()
    else:
        command, counters = quotient(data, directory)
    proc = subprocess.run(list(map(str, command)), text=True, input=source, capture_output=True)
    if proc.returncode:
        raise SystemExit(proc.stderr)
    actual = json.loads(proc.stderr)
    check_keys = ("n", "found", *counters) if data.get("method") == "reflect207" else ("n", "q", "found", *counters)
    for key in check_keys:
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
