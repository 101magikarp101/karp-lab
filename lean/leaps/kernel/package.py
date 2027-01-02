"""Collect the proof as Leaps in Bounds modules. Usage: package.py Main200 upper200 OUTDIR [UNUSED]
UNUSED is the output of unused.lean. The declarations it lists are left out, except in the generators.
Writes OUTDIR/LeapsInBounds/Proofs/Zarankiewicz18/*.lean and OUTDIR/order.txt (build levels)."""
import re, sys
from pathlib import Path
main, thm, out = sys.argv[1], sys.argv[2], Path(sys.argv[3])
drop = {}
for l in open(sys.argv[4]) if len(sys.argv) > 4 else []:
    m, a, b, _ = l.split(' ', 3)
    if not m.startswith(('Gen', 'Tab', 'RowTab', 'GroupTab', 'Say')): drop.setdefault(m, set()).update(range(int(a), int(b) + 1))
here = Path(__file__).resolve().parent
src = lambda m: next((p for d in ('kernel', 'exact') if (p := here.parent / d / f'{m}.lean').exists()), None)
folder = 'Zarankiewicz18' if main == 'Main200' else f'Zarankiewicz18Upper{thm[5:]}'  # 200 is published under the first name
pre = f'LeapsInBounds.Proofs.{folder}'
level, text = {}, {}
def visit(m):
    if m in level: return level[m]
    lines = src(m).read_text().split('\n'); gone = drop.get(m, set())
    for i in sorted(gone, reverse=True):  # options for the next declaration only
        while i > 1 and re.match(r'set_option .* in$', lines[i - 2]): i -= 1; gone.add(i)
    s = '\n'.join(l for i, l in enumerate(lines, 1) if i not in gone); deps = [d for d in re.findall(r'^import (\S+)$', s, re.M) if '.' not in d and src(d)]
    level[m] = 1 + max([visit(d) for d in deps], default=0)
    for d in deps: s = re.sub(rf'^import {d}$', f'import {pre}.{d}', s, flags=re.M)
    s = re.sub(r'^#print axioms.*\n', '', s, flags=re.M)
    s = re.sub(r'\n{3,}', '\n\n', s)
    k = max([x.end() for x in re.finditer(r'^import .*\n', s, re.M)], default=0)
    extra = f'theorem {thm} : LeapsInBounds.Zarankiewicz.UpperBound 18 4 {thm[5:]} := Karp.{thm}\n' if m == main else ''
    text[m] = s[:k] + f'\nnamespace {pre}\n' + s[k:].rstrip('\n') + f'\n{extra}end {pre}\n'
    return level[m]
visit(main)
dst = out / 'LeapsInBounds/Proofs' / folder; dst.mkdir(parents=True, exist_ok=True)
for f in dst.glob('*.lean'): f.unlink()
for m, s in text.items(): (dst / f'{m}.lean').write_text(s)
n = max(level.values())
(out / 'order.txt').write_text('\n'.join(' '.join(sorted(m for m in level if level[m] == i)) for i in range(1, n + 1)) + '\n')
print(len(text), 'modules,', sum(map(len, text.values())), 'bytes')
