# Kernel proof of z(18;4) ≤ 198 (excluding weight 199), unfinished

**Stopped on 2 January 2027. 198 is not proved:** 3 of the 24 width-11 modules, the width-10 search and the caps pass.
Leaps in Bounds would refuse it as weaker than the attested 196. See `NEXT_STEPS.md`.

A core `k@w` is a 17 × k zero-one matrix of weight `w` in which no three rows share four
columns. The final statement is in `lean/leaps/kernel/Main198.lean`. It needs

- no core 10@105 whose outside columns can hold more than 80 ones, and no core 10@106;
- no core 11@111 with outside excess above 6, none of weight 112 with excess above 3, none of weight 113;
- older bounds for nine or fewer lines, and integer weights on pairs of degrees (`weights-199.json`).

## Files

| File | Use |
|---|---|
| `search.cpp` | native search: symmetry tree, grouped search for rows of size 6, decisions and costs for the Lean generator |
| `generate.py` | writes `Six105`, `Six111`, `RunsB*`, `RunsA*` from that output |
| `lp.py`, `weights-199.json` | degree weights, exact check, `Weights199.lean` |
| `picks.cpp`, `finish.cpp` | tests of the rules for the outside columns |
| `regular.py`, `reduce197.py` | which degree patterns remain at weight 198 (see below) |

Nothing here is trusted. The decisions only say where a prefix is extended by rows of size 6
and how the work is split into theorems. The kernel checks every step.

## Replay (from the repository root, macOS, g++ 16, Lean 4.37.1)

```sh
mkdir -p build/k198 && cd build/k198
g++-16 -O3 -march=native -std=c++20 -o search ../../experiments/z18/kernel-198/search.cpp -pthread
HINT=h105.txt STAT=s105.txt PM=62 TH=3 TL=60 ./search 10 105 1
HINT=h111.txt STAT=s111.txt PM=62 LIM=500 CL=1500 TH=6 TL=90 ./search 11 111 1
cd ../.. && python3 experiments/z18/kernel-198/generate.py build/k198
SKIP_REPLAY=1 lean/leaps/kernel/package.sh Main198 upper198 1
```

Without pruning the package is over the 500 kB limit. `lean/leaps/kernel/unused.lean` lists the declarations that the
theorem does not use. Run it on a copy of `Main198` that imports only `RunsB0` and assumes `done11`, with the extra roots
`Karp.Part.nil Karp.Part.split Karp.Part.step Karp.Goes.nil Karp.Goes.step Karp.skipG Karp.runT Karp.K11.six Karp.K11.go`,
and pass the output as `UNUSED=file` to `package.sh`.

`PM` is the largest pool of rows of size 6 that is searched without extending the prefix, `LIM` the
number of nodes and `CL` the number of cores after which a prefix is extended. Runs are deterministic.

## Native counts

| | 10@105 | 11@111 |
|---|---:|---:|
| prefixes of rows of size ≥ 7 | 54 | 4,537 |
| prefixes after extension | 1,470 | 14,966 |
| search nodes | 7,381 | 556,400 |
| cores, labelled | 204 | 298,700 |

## Speed: what matters in the Lean 4.36 kernel

The kernel caches results in hash tables, and a number is hashed by its low 64 bits only. Families of
large numbers whose low bits agree make every lookup scan the whole family. Three cases cost a factor
of 4 to 10 here: flags at multiples of 32 bits, masks after many intersections, and packed counts
with an empty lowest field. The remedies are a tag in the low 64 bits, or passing a field number in
place of the flags. Time grows with the number of cores per theorem otherwise. Memory is about
1 MB per core and is freed between theorems, so each theorem gets at most about 2,500 cores.

## Weight 198 (towards z(18;4) ≤ 197), floating point only

The degree linear program has a strictly regular core. Suppose no ten lines that cross a line carry
more than 112, and no eleven that cross a line of degree at most 13 carry more than 121. Then there are
weights for which every line has positive slack, except lines that cross eleven lines of degree 11,
which have slack 0 (`reduce197.py`, margin 0.179; 0.165 if the rule on eleven holds only up to degree
12). The slacks sum to 0, so every line crosses eleven lines of degree 11. All degrees are then at
least 11, and the weight is 198 = 18·11, so all are 11. Hence 197 follows from three claims:

1. no 11@111 at weight 198: the cores of the 198 proof, with outside excess at most 4 instead of 6.
   Two samples (12,674 cores) pass in the kernel, at up to three times the cost;
2. no 10@103 at weight 198: about 1.1e7 labelled cores and 7.4e6 search nodes natively;
3. no 18 × 18 matrix without the 4 × 4 pattern has all row and column degrees 11. For an anchor row this
   means a core 11@110 with all column sums 10 and outside columns of weight exactly 11. Such cores are
   few (an estimate from sampling: 3e4 to 6e4 classes), but a search by rows visits about 5e9 partial sets.

With 113 in place of 112 the program is feasible, for example through a line of degree 11 that crosses
degrees 12, 11 (nine times), 10.
