"""Compare the actual C++ enumerators to slow, definition-level controls."""
from itertools import combinations, combinations_with_replacement
import json
from math import gcd
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from verifiers.sums import validate


def slow(n, k):
    for row in combinations(range(n), k):
        if len({(x+y) % n for x, y in combinations_with_replacement(row, 2)}) == k*(k+1)//2:
            yield row


def canonical(n, row):
    return min((tuple(sorted((x-u)*pow(v-u, -1, n) % n for x in row))
                for u in row for v in row if gcd(v-u, n) == 1), default=None)


class Modular(unittest.TestCase):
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

    def test_controls(self):
        for n, k, outcome in ((73, 9, 'exists'), (83, 10, 'empty')):
            out = subprocess.check_output(['build/prime_obstruction', str(n), str(k)])
            self.assertEqual(json.loads(out.splitlines()[-1])['result'], outcome)
