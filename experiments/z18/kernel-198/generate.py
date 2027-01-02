"""Write the modules Six105, Six111, RunsB*, RunsA* in lean/leaps/kernel from the output of search.cpp.
Usage: generate.py DIR   where DIR holds h105.txt s105.txt h111.txt s111.txt (see README.md).
Decisions only steer the search. The kernel checks every step, so a wrong decision cannot give a wrong theorem."""
import sys, glob, os
K = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../lean/leaps/kernel/'); H = sys.argv[1] + '/'
cost = lambda n, c, s: .9 * n + 4 * c + 8  # ms, from search nodes, cores and (unused) nodes in small rows. Memory is about proportional to it
def parts(hints, stat, limit):
    """Theorems: (first prefix, number of prefixes, None) or (prefix, 1, list for each of its completions)."""
    S = [[] for _ in hints]
    for l in open(stat): i, n, c, s = map(int, l.split()); S[i].append(cost(n, c, s))
    out = []; a = 0; run = 0
    for i, h in enumerate(hints):
        t = sum(S[i]) + len(h)
        if t > limit:
            if i > a: out.append((a, i - a, None))
            g = []; it = iter(S[i]); cur = 1; r = 0
            for ch in h:
                if ch in '12': continue
                if ch == '3': g.append(0); continue  # no room left: cheap, stays in the tree
                x = next(it)
                if r and r + x > limit: cur += 1; r = 0
                r += x; g.append(cur)
            out.append((i, 1, g)); a = i + 1; run = 0; continue
        if run and run + t > limit: out.append((a, i - a, None)); a = i; run = 0
        run += t
    if a < len(hints): out.append((a, len(hints) - a, None))
    return out
for k, tag, need, limit, per, pre in [(10, 'B105', 105, 7000, 99, 'RunsB'), (11, 'A111', 111, 7000, 16, 'RunsA')]:
    hints = open(f'{H}h{need}.txt').read().split(); P = parts(hints, f'{H}s{need}.txt', limit)
    s = f'import Gen2\nimport Tree111\nset_option maxRecDepth 100000\nnamespace Karp\nsixTrees {k} {tag} {" ".join(str(p[0]) for p in P)} by "{"".join(hints)}"\n'
    thms = []; ups = []
    for i, (a, n, g) in enumerate(P):
        if g:
            s += f'splitTree {k} {tag} {i} {a} by {" ".join(map(str, g))}\n'; m = max(g); n = sum(x > 0 for x in g); b = 0
            go = 'Goes.nil'
            for j in range(1, m + 1):
                z = g.count(j); thms.append((i, f'theorem s{i}_{j} : upto (fun i => go (fld 160 {tag}.L{i} i)) {z} {b} = true := by decide +kernel\n'))
                go = f'({go}.step s{i}_{j})'; b += z
            thms.append((i, f'theorem r{i} : runT 160 {tag}.front (six (skipG go {tag}.L{i} {n} {tag}.T{i} {tag}.P{i})) {tag}.t{i} {a} = true := by decide +kernel\n'))
            ups.append(f'Part.split PREV {go} r{i} (by decide +kernel)')
        else:
            thms.append((i, f'theorem r{i} : runT 160 {tag}.front (six go) {tag}.t{i} {a} = true := by decide +kernel\n'))
            ups.append(f'Part.step PREV r{i} (by decide +kernel)')
    open(f'{K}Six{need}.lean', 'w').write(s + 'end Karp\n')
    for f in glob.glob(K + pre + '*.lean'): os.remove(f)
    prev = None; last = 'Part.nil'; done = 0
    files = [thms[i:i + per] for i in range(0, len(thms), per)]
    for fi, ts in enumerate(files):
        s = (f'import {prev}\n' if prev else f'import SixFacts\nimport Six{need}\n') + f'''/-! Completions of prefixes for width {k}. Each part imports the previous one, so that they build one at a time. -/
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K{k}
''' + ''.join(t for _, t in ts)
        # prefixes whose theorems are all there
        end = len(P) if fi == len(files) - 1 else files[fi + 1][0][0]
        for i in range(done, end):
            s += f'theorem up{i} : Part 160 {tag}.front (Fine six go) 0 {P[i][0] + P[i][1]} := {ups[i].replace("PREV", last)}\n'; last = f'up{i}'
        done = end
        open(f'{K}{pre}{fi}.lean', 'w').write(s + f'end Karp.K{k}\n'); prev = f'{pre}{fi}'
    print(pre, len(files), 'modules', len(thms), 'theorems; last', last, 'split prefixes', sum(p[2] is not None for p in P))
