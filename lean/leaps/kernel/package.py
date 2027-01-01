"""Collect the proof as Leaps in Bounds modules. Usage: package.py Main200 upper200 OUTDIR
Writes OUTDIR/LeapsInBounds/Proofs/Zarankiewicz18/*.lean and OUTDIR/order.txt (build levels)."""
import re, sys
from pathlib import Path
main, thm, out = sys.argv[1], sys.argv[2], Path(sys.argv[3])
here = Path(__file__).resolve().parent
src = lambda m: next((p for d in ('kernel', 'exact') if (p := here.parent / d / f'{m}.lean').exists()), None)
pre = 'LeapsInBounds.Proofs.Zarankiewicz18'
level, text = {}, {}
def visit(m):
    if m in level: return level[m]
    s = src(m).read_text(); deps = [d for d in re.findall(r'^import (\S+)$', s, re.M) if '.' not in d and src(d)]
    level[m] = 1 + max([visit(d) for d in deps], default=0)
    for d in deps: s = re.sub(rf'^import {d}$', f'import {pre}.{d}', s, flags=re.M)
    s = re.sub(r'^#print axioms.*\n', '', s, flags=re.M)
    k = max([x.end() for x in re.finditer(r'^import .*\n', s, re.M)], default=0)
    extra = f'theorem {thm} : LeapsInBounds.Zarankiewicz.UpperBound 18 4 {thm[5:]} := Karp.{thm}\n' if m == main else ''
    text[m] = s[:k] + f'\nnamespace {pre}\n' + s[k:].rstrip('\n') + f'\n{extra}end {pre}\n'
    return level[m]
visit(main)
dst = out / 'LeapsInBounds/Proofs/Zarankiewicz18'; dst.mkdir(parents=True, exist_ok=True)
for f in dst.glob('*.lean'): f.unlink()
for m, s in text.items(): (dst / f'{m}.lean').write_text(s)
n = max(level.values())
(out / 'order.txt').write_text('\n'.join(' '.join(sorted(m for m in level if level[m] == i)) for i in range(1, n + 1)) + '\n')
print(len(text), 'modules,', sum(map(len, text.values())), 'bytes')
