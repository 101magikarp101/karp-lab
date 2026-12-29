"""Summarize completed load-103 tasks. Ignore running or noncanonical cases."""
from hashlib import sha256
from pathlib import Path
import sys

base = Path(sys.argv[1])
print("depth\ttask\tleaves\tsupports\tpacked\tempty\tcores_sha256")
for file in sorted(base.glob("*.err"), key=lambda p: int(p.stem)):
    i = int(file.stem)
    done = [s for s in file.read_text().splitlines() if s.startswith('done-task\t')]
    if not done:
        continue
    if len(done) != 1:
        raise ValueError(file)
    _, j, leaves, supports, n = done[0].split()
    n = int(n)
    data = file.with_suffix('.out').read_bytes()
    if int(j) != i or len(data.splitlines()) != n:
        raise ValueError(file)
    if n:
        result = file.with_suffix('.result')
        if not result.exists():
            continue
        verdicts = result.read_text().splitlines()
        if len(verdicts) != n:
            raise ValueError(result)
        for k, line in enumerate(verdicts):
            index, load, _, _, _, status = line.split()
            if int(index) != k or load != '103' or status != 'empty':
                raise ValueError((result, line))
    print(5 if i>=2242 else 4,i,leaves,supports,n,n,sha256(data).hexdigest(),sep='\t')
