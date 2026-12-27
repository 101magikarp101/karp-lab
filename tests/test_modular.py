"""Compare the actual C++ enumerators to slow, definition-level controls."""
from itertools import combinations, combinations_with_replacement
import json
from math import gcd
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from experiments.checkseven import load_counts
from verifiers.sums import validate


def slow(n, k):
    for row in combinations(range(n), k):
        if len({(x+y) % n for x, y in combinations_with_replacement(row, 2)}) == k*(k+1)//2:
            yield row


def canonical(n, row):
    return min((tuple(sorted((x-u)*pow(v-u, -1, n) % n for x in row))
                for u in row for v in row if gcd(v-u, n) == 1), default=None)


class Modular(unittest.TestCase):
    def test_seven_image_tables(self):
        rows = [list(map(int, line.split())) for line in
                Path("experiments/library207.txt").read_text().splitlines()]
        counts = load_counts(rows)
        self.assertEqual(len(counts), 120)
        self.assertEqual(sum(counts.values()), 624966)
        self.assertEqual((min(counts.values()), max(counts.values())), (4812, 5579))

    def test_prime_decision(self):
        for n in (5, 7, 11, 13, 17, 19, 23):
            for k in (3, 4, 5, 6):
                for binary in ('prime_obstruction', 'distances'):
                    with self.subTest(binary=binary, n=n, k=k):
                        out = subprocess.check_output([f'build/{binary}', str(n), str(k)])
                        result = json.loads(out.splitlines()[-1])
                        if binary == 'prime_obstruction':
                            self.assertTrue(result['full_domain'])
                        if result['result'] == 'exists':
                            self.assertIn(tuple(result['witness']), slow(n, k))
                        else:
                            self.assertEqual(result['result'], 'empty')
                            self.assertFalse(any(slow(n, k)))

    def test_distance_search(self):
        # An empty instance must also exhaust the case with neither triple.
        lines = subprocess.check_output(['build/distances', '83', '10']).splitlines()
        self.assertEqual([json.loads(line)['forced'] for line in lines[:-1]], [3, 4, 0])
        self.assertEqual(json.loads(lines[-1])['result'], 'empty')
        for modulus in ('15', '193'):
            self.assertNotEqual(subprocess.run(['build/distances', modulus, '4'],
                                               capture_output=True).returncode, 0)

    def test_distance_list(self):
        for n, k in ((9, 3), (13, 4), (15, 4), (19, 4), (21, 5), (23, 6)):
            proc = subprocess.run(["build/distances", str(n), str(k), "--list"],
                                  capture_output=True, check=True, text=True)
            stats = [json.loads(line) for line in proc.stderr.splitlines()]
            self.assertEqual([entry["forced"] for entry in stats[:-1]], [3, 4, 0])
            rows = [tuple(map(int, line.split())) for line in proc.stdout.splitlines()]
            self.assertEqual(stats[-1], dict(p=n, goal=k, witnesses=len(rows), complete=True))
            expected = {canonical(n, row) for row in slow(n, k)}
            self.assertEqual({canonical(n, row) for row in rows}, expected)

    def test_odd_composite_decision(self):
        for n in (9, 15, 21, 25):
            for k in (4, 5):
                with self.subTest(n=n, k=k):
                    out = subprocess.check_output(["build/distances", str(n), str(k), "--units"])
                    result = json.loads(out.splitlines()[-1])
                    if result["result"] == "exists":
                        self.assertIn(tuple(result["witness"]), slow(n, k))
                    else:
                        self.assertEqual(result["result"], "empty")
                        self.assertFalse(any(slow(n, k)))
        for n, k in ((15, 3), (18, 5), (257, 5)):
            proc = subprocess.run(["build/distances", str(n), str(k), "--units"],
                                  capture_output=True)
            self.assertNotEqual(proc.returncode, 0)

    def test_orbits(self):
        for n in range(7, 23):
            for k in (3, 4, 5):
                proc = subprocess.run(['build/modular', str(n), str(k), '0'],
                                      capture_output=True, check=True)
                expected = {canonical(n, row) for row in slow(n, k)} - {None}
                found = {tuple(map(int, s.split())) for s in proc.stdout.splitlines()}
                self.assertEqual(expected, found, (n, k))

    def test_anchored_translation(self):
        with TemporaryDirectory() as tmp:
            library = Path(tmp) / 'rows'
            library.write_text("0 1 3\n0 1 4\n0 1 5\n")
            args = ['build/quotient', '12', '6', '2', '3', library, '-',
                    '0', '1601', '10', '100', '-', '--anchor']
            proc = subprocess.run(args, capture_output=True, check=True, text=True)
            self.assertTrue(json.loads(proc.stderr)['anchored'])
            self.assertEqual(validate(proc.stdout)[:4], ('cyclic', 12, 4, 0))
            args[2] = '0'
            self.assertNotEqual(subprocess.run(args, capture_output=True).returncode, 0)

    def test_short_orbits(self):
        words = {int(line.split()[1]): line.split()[-1] for line in
                 Path("records/cyclic16.tsv").read_text().splitlines()}
        for n in (204, 205, 206):
            # Supply the first row of each group of four colours. At 204
            # the solver reconstructs the fourth row from its cosets.
            labels = "048" if n == 204 else "048C"
            library = "".join(" ".join(str(i) for i, c in enumerate(words[n]) if c == label)
                              + "\n" for label in labels)
            proc = subprocess.run(["build/develop", str(n)], input=library,
                                  text=True, capture_output=True, check=True)
            self.assertEqual(validate(proc.stdout)[:4], ("cyclic", n, 16, 0))

    def test_reflection_tail(self):
        data = next(d for d in map(json.loads, Path("experiments/cyclic16.jsonl")
                                   .read_text().splitlines()) if d["n"] == 203)
        core = data["core"]
        proc = subprocess.run(["build/reflection_tail", core],
                              capture_output=True, check=True, text=True)
        self.assertEqual(validate(proc.stdout)[:4], ("cyclic", 203, 16, 0))
        broken = "." + core[1:].replace(".", "0", 1)
        self.assertNotEqual(subprocess.run(["build/reflection_tail", broken],
                                           capture_output=True).returncode, 0)

    def test_bounded_search(self):
        command = ["build/reflect207", "1607", "1"]
        library = "0 1 3 7 12 22 36 62 92 108 131 156 176\n"
        proc = subprocess.run(command, input=library, text=True, capture_output=True, check=True)
        self.assertEqual(json.loads(proc.stderr)["eligible"], 7656)
        self.assertEqual(proc.stdout, "")
        self.assertNotEqual(subprocess.run(command, input="", text=True,
                                           capture_output=True).returncode, 0)
        proc = subprocess.run(["build/reflect207", "1607", "9", "4"], input=library,
                              text=True, capture_output=True, check=True)
        self.assertEqual(json.loads(proc.stderr)["trials"], 9)
        self.assertEqual(json.loads(proc.stderr)["batch_size"], 4)
        self.assertEqual(proc.stdout, "")

    def test_dense(self):
        library = "0 1 3 7 12 22 36 62 92 108 131 156 176\n"
        command = ["build/reflect207", "2200", "9", "4", "--dense"]
        for args in (command, command + ["--short-centre"]):
            proc = subprocess.run(args, input=library, text=True,
                                  capture_output=True, check=True)
            result = json.loads(proc.stderr)
            self.assertTrue(result["dense"])
            self.assertEqual(result["trials"], 9)
            self.assertGreaterEqual(result["scored"], 9)
            self.assertLessEqual(5*result["pivot_rows"], result["tail_rows"])

    def test_short_centre(self):
        library = "0 1 3 7 12 22 36 62 92 108 131 156 176\n"
        command = ["build/reflect207", "2100", "9", "4", "--short-centre"]
        proc = subprocess.run(command, input=library, text=True,
                              capture_output=True, check=True)
        self.assertEqual(json.loads(proc.stderr)["short_centres"], 1)
        self.assertEqual(proc.stdout, "")

    def test_controls(self):
        for n, k, outcome in ((73, 9, 'exists'), (83, 10, 'empty')):
            out = subprocess.check_output(['build/prime_obstruction', str(n), str(k)])
            self.assertEqual(json.loads(out.splitlines()[-1])['result'], outcome)
