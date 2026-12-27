import itertools
import json
from pathlib import Path
import subprocess
import sys
import unittest

from verifiers.sums import validate


def crosscheck(text, *args):
    return subprocess.run(["build/differences", *args], input=text, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).returncode


class Checks(unittest.TestCase):
    def test_sums_and_differences(self):
        # 0,1,3 is a perfect ruler mod 7, but not mod 6 (antipodes).
        for line in ["cyclic 7 5 0 0010234", "interval 6 4 0 001023",
                     "rulers 6 1 3 00.0..", "cyclic 1 1 0 0", "rulers 4 2 2 0110", "rulers 8 2 3 00.01.11"]:
            validate(line)
            self.assertEqual(crosscheck(line), 0)

    def test_reject(self):
        for line in ["", "   ", "cyclic 6 4 0 001023", "cyclic 2 1 0 00",
                     "cyclic 7 5 0 001023.", "interval 3 1 0 000", "interval 5 2 0 00100",
                     "rulers 6 2 3 00.0..", "rulers 6 1 3 00.00.", "rulers 1 1 0 .",
                     "rulers 4 1 3 0.0A", "cycle 1 1 0 0", "cyclic 1 1 0 0 extra",
                     "interval 01 1 0 0", "interval -1 1 0 0", "interval 1 37 0 0",
                     "interval 2 2 0 0", "rulers 4 2 2 02.1", "rulers 8 2 3 000.1.11"]:
            with self.assertRaises(ValueError, msg=line):
                validate(line)
            self.assertEqual(crosscheck(line), 1, msg=line)

    def test_gap(self):
        sample = "cyclic 1 2 0 0\ncyclic 3 3 0 012\ninterval 2 2 0 01\n"
        for missing in (sample, sample+"cyclic 2 3 0 01\n"):
            self.assertEqual(crosscheck(missing, "3", "2"), 1)
            result = subprocess.run([sys.executable, "-O", "verifiers/sums.py", "--through",
                                     "3", "--colours", "3"], input=missing, text=True,
                                    capture_output=True)
            self.assertEqual(result.returncode, 0 if missing != sample else 1)
        self.assertEqual(crosscheck(sample+"cyclic 2 2 0 01\n", "3", "3"), 0)

    def test_small_thresholds(self):
        for family, upper in (("interval", 8), ("cyclic", 5)):
            choices = []
            for n in range(1, upper+1):
                found = False
                for x in itertools.product("01", repeat=n):
                    s = f"{family} {n} 2 0 {''.join(x)}"
                    try:
                        validate(s)
                    except ValueError:
                        continue
                    choices.append(s)
                    found = True
                self.assertEqual(found, n < upper)
            self.assertEqual(crosscheck("\n".join(choices)), 0)

    def test_punctured207(self):
        text = Path("records/punctured207.tsv").read_text()
        family, n, k, j, word = validate(text)
        self.assertEqual((family, n, k, j), ("cyclic", 207, 17, 0))
        self.assertEqual(crosscheck(text), 0)
        self.assertEqual(word[0], "G")
        self.assertEqual([word.count(c) for c in "0123456789ABCDEFG"],
                         [13]*14 + [12, 12, 1])
        for x in range(1, n):
            self.assertEqual(int(word[x], 16) ^ 1, int(word[-x], 16))

    def test_cyclic_records(self):
        for k, expected in [(15, list(range(155, 181))), (16, [*range(181, 207), 208])]:
            name = f"cyclic{k}"
            lines = Path(f"records/{name}.tsv").read_text().splitlines()
            self.assertEqual([validate(line)[:4] for line in lines],
                             [('cyclic', n, k, 0) for n in expected])
            log = Path(f"experiments/{name}.jsonl").read_text().splitlines()
            searches = [json.loads(line) for line in log]
            self.assertEqual([data['n'] for data in searches], expected)
            self.assertTrue(all(data['found'] for data in searches))

    def test_data_counts(self):
        for src, expected in (("yang",154), ("rrg",13), ("xfl",13)):
            lines = Path(f"problems/benchmarks/{src}.tsv").read_text().splitlines()
            self.assertEqual(len(lines), expected)
            self.assertEqual(len({validate(line)[:4] for line in lines}), expected)
