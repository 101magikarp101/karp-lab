"""Compare two indexed strip lists up to permuting the seven added columns."""
import argparse


def read(path):
    with open(path) as source:
        strips = []
        for line in source:
            index, *masks = map(int, line.split())
            if len(masks) != 7 or not all(0 <= mask < 1024 for mask in masks):
                raise ValueError(f"invalid strip in {path}: {line}")
            strips.append((index, tuple(sorted(masks))))
    return sorted(strips)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first")
    parser.add_argument("second")
    args = parser.parse_args()
    first, second = read(args.first), read(args.second)
    if first != second:
        raise SystemExit(f"strip lists differ ({len(first)} and {len(second)} entries)")
    print(len(first))


if __name__ == "__main__":
    main()
