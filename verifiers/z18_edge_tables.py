"""Check representative maps and compare the independent strip enumerations."""
import argparse
from pathlib import Path


def rows(path):
    return [tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()]


def supports(path):
    data = rows(path)
    result = {(i, tuple(sorted(strip))) for i, *strip in data}
    if len(result) != len(data) or any(len(strip) != 7 for _, strip in result):
        raise ValueError(f"bad or duplicate strip in {path}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("strip59", type=Path)
    parser.add_argument("strip60", type=Path)
    args = parser.parse_args()
    root = Path("experiments/z18")
    corners = {w: rows(root / f"edge-all{w}.tsv") for w in (59, 60)}
    pending = {(w, i) for w, blocks in corners.items() for i in range(len(blocks))}
    for w, i, *maps in rows(root / "edge-isomorphisms.tsv"):
        r, c = maps[:10], maps[10:]
        if sorted(r) != list(range(10)) or sorted(c) != list(range(10)):
            raise ValueError("bad relabelling")
        a, b = corners[w][0], corners[w][i]
        if any((a[j] >> k & 1) != (b[r[j]] >> c[k] & 1)
               for j in range(10) for k in range(10)):
            raise ValueError("invalid relabelling")
        pending.remove((w, i))
    if pending:
        raise ValueError("missing relabellings")
    print("PASS all corner relabellings")
    for name, expected, independent in (
        ("one59", 386, args.strip59), ("all60", 2592, args.strip60)
    ):
        saved = supports(root / f"edge-{name}-strips.tsv")
        if len(saved) != expected or saved != supports(independent):
            raise ValueError(f"mismatched {name} strips")
        print(f"PASS {name}: all {expected} strips agree")


if __name__ == "__main__":
    main()
