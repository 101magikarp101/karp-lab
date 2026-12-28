"""Replay proof of 199 after building the executables in docs/z18.md."""
from concurrent.futures import ThreadPoolExecutor
from subprocess import check_output
import sys


def check(job):
    args, expected = job
    result = check_output(args, text=True)
    if not result.startswith(expected):
        raise RuntimeError((args, result))
    print(*args, result.strip().splitlines()[-1], flush=True)


jobs = [
    ([sys.executable, 'verifiers/z18_bound.py', 'build/'+exe], 'build/'+exe)
    for exe in ('rect', 'rect2')
] + [
    (['build/more','9'], 'excluded |'),
    (['build/rect2','restore','9'], 'excluded |'),
    (['build/rect','17','11','112','square'], '6715 cores, 0 possible\n'),
    (['build/rect2','square','11'], '17425 cores, 0 possible\n'),
    ([sys.executable,'verifiers/z18_profiles.py'], '1007 profiles, minimum slack 22'),
    (['build/profiles'], '1007 profiles, minimum load excess 2'),
]
with ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(check, jobs))
print('PASS upper 199')
