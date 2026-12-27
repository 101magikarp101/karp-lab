# Sixteen colours on cyclic groups

The parameter $M(16)$ is the first positive order that needs more than
sixteen Sidon classes. Colourability at a larger order does not imply
colourability at a smaller order. Run `make verify16` to check each
modulus in the claimed range by sums and again by displacements.

## How to read the constructions

The [words](../records/cyclic16.tsv) give one colour per residue starting
at zero. Each line can be checked without the search code. The
[search log](../experiments/cyclic16.jsonl) records the choices used to
find the words. All the constructions use orbits of affine maps.

### Translations

For a divisor $g$ of both the order $n$ and the number of colours, use
translation by $p=n/g$. A Sidon row with distinct residues modulo $p$
has $g$ disjoint translates. They cover every site above its projected
residues. An exact cover of the $p$ residues by $16/g$ projected rows
therefore lifts to a colouring. At 184, 188 and 192 we used $g=4$.

### Reflections

Use $f(x)=-x$ at odd orders and $f(x)=1-x$ at even orders. Start with a few
pairs of classes and search for the remaining pairs. A typical
pair consists of a Sidon row $A$ and $f(A)$, with no overlap.

At odd orders the fixed point 0 needs special treatment. Choose the first
row to contain 0 and no two distinct opposite points. The second class
is $f(A) \setminus \{0\}$. Deleting the centre preserves the Sidon
property, and the two classes cover a union of whole orbits. The remaining
sites now come in free pairs at both odd and even orders.

For the quotient solver, `period = 0` indicates reflection. The `core`
string fixes the initial classes and uses dots for uncoloured sites.
The solver projects
each remaining legal row to the pairs it meets, rejecting any row that
uses a pair twice. Each selected row and its reflection then fill exactly
those pairs.

### Fixing the first translated row

At 200 and 208 we again used groups of four translations. With
`--anchor` the solver takes the first row directly from the library.
If a cover uses an affine image $uA+t$, the inverse affine map sends
this row back to $A$ and permutes the translation cosets. The other rows
are still affine images of their respective bases. For each such first
row we can discard duplicate projected supports before searching the
remaining sites. The replay selects this option for `anchored` entries.

### Enumerating the last reflection pairs

At 201 and 202 we sampled five pairs of classes from affine images of
13-mark rows. This leaves 36 reflection pairs to cover with three
12-mark rows and their images. The [tail solver](../solvers/reflection_tail.cpp)
generates rows directly on these sites. It handles 24 remaining pairs
in the same way, using two rows.

Take the sites in orbit order. Pick at most one site from each pair and
use the smaller member of the first selected pair to fix the orientation.
Keep only distinct circular distances. At even orders the distance
$n/2$ is forbidden because the two directions coincide. Store each
completed row by the pairs it occupies. Some row in a cover must use
the first orbit. After choosing that row and, if necessary, a second
disjoint one, look up the exact complement.

At order 203 the first six pairs of classes come from 13-mark rows,
with the duplicate centre removed. To find this core, we sampled three
pairs and listed all projected rows disjoint from them. We chose three
more mutually disjoint rows from that list. This left 24 reflection
pairs. Of the 38 eligible 12-mark rows found on these sites, two had
complementary supports. With their reflections they complete the cover.

Entries with `method = reflection_tail` store the sampled core directly.
Their `rows` count includes every orientation retained by this rule.

### Four images of a row

For 204 through 206 the [development solver](../solvers/develop.cpp)
uses the following groups of four transformations. Each transformation
preserves Sidon sets because its multiplier is a unit.

| Order | Generators | Orbits of size four | Other orbit |
|---:|---|---:|---|
| 204 | $x \mapsto x+51$ | 51 | None |
| 205 | $x \mapsto 32x$ | 51 | The singleton $\{0\}$ |
| 206 | $x \mapsto -x$ and $x \mapsto x+103$ | 51 | The pair $\{0,103\}$ |

At 205, $32^2 \equiv -1 \pmod{205}$, so the multiplier has order four.
At 206 the two involutions commute. In each case we seek four rows whose
projections partition the orbits and which contain at most one site
per orbit. Taking four images of each row gives sixteen classes. On a
short orbit, keep each site in just the first class that receives it.
Deleting repeated sites preserves the Sidon property.

At 204 three 13-mark rows leave twelve cosets. For the last row we
choose one site in each of these cosets by backtracking, rejecting
antipodes and repeated circular distances. We may fix the first choice
because translation by 51 preserves all the cosets.

At 205 and 206 all four rows initially have size 13. Some row must
meet the orbit of 0. Multiplication by a unit permutes the orbits and
preserves this distinguished orbit. We can therefore normalize the
multiplier of that row to 1. After choosing it and two more disjoint
rows, the solver looks up the fourth by its exact support.

For `method = develop`, the replay generates the 13-mark library with
`build/modular n 13 0` and passes it to `build/develop n`. The log counts
distinct projected rows, possible first supports and tested complements.
Generating each library took about two CPU minutes in the original runs.

## Replaying a search

Build the programs with `make`, then choose one or more saved orders.

```sh
python3 experiments/replay.py 155 181 184 193 201
```

The replay starts from the saved core for reflections. It rebuilds any
required libraries, repeats the search, compares the work counts and
requires an exact match to the saved word. Use GNU C++20 with
libstdc++ for the same shuffle order. Verification of the words is
independent of this ordering.

For the quotient solver, `profile` counts the rows of lengths `size`
and `size - 1` in the quotient. The library limit is `base_cap`, with
`short_cap` overriding it for the shorter rows when present. Zero means
no limit. The two counts in `eligible` include repeated projections.
A failed search in any of these restricted families gives no lower bound
on the number of colours needed.

## The remaining order, 207

The [size bound at 207](obstruction.md#fourteen-marks-at-207-and-209)
limits every class to 13 marks. Since
$207=15 \cdot 13+12$, the class sizes are forced. Under reflection,
place 0 in one 13-mark row and delete it from its image. Then seven
more pairs of full 13-mark rows must cover the remaining sites.

### Counting the projected rows

Each pair $\{x,-x\}$ gives one site, represented by $1\le x\le 103$.
A full row may use neither zero nor both points of a site if it is
to be disjoint from its reflection. For a fixed 13-mark base, a
translation $t$ violates this rule precisely when
$2t=-(x+y)\pmod{207}$ for two marks of the base, allowing $x=y$.
The 91 unordered sums are distinct and 2 is invertible. Thus exactly
$207-91=116$ translations work.

The [projection check](../experiments/projections207.py) takes each of
the $493\cdot116$ translated rows and scales it by the 66 units up to
sign. Every orbit has size 66, and their least masks are all different.
This gives **3,774,408 distinct projected rows**. Units act transitively
on sites with the same greatest common divisor with 207, so the number
of rows through a site depends only on that divisor.

| Greatest common divisor | Sites | Rows per site |
|---:|---:|---:|
| 1 | 66 | 476,262 |
| 3 | 22 | 476,709 |
| 9 | 11 | 476,478 |
| 23 | 3 | 475,530 |
| 69 | 1 | 478,566 |

Run `make library207` followed by
`python3 experiments/projections207.py < build/207.txt` to check these
counts. They describe the full library before any prefix is fixed.

### A bounded reflection search

The [sampler](../solvers/reflect207.cpp) fixes the first row as above
and samples two further disjoint projected rows. That leaves 65 pairs
for five projected rows. Exactly one of the five rows covers the first
remaining pair. By handling that choice separately, the solver can
store the other 64 coordinates in one machine word. It chooses rows
covering the first uncovered pair at each step, then looks up the
exact complement.

From the repository root, build the library once and choose a seed and
a number of trials. This example repeats the first batch.

```sh
make all library207
build/reflect207 1607 3500 < build/207.txt > build/207.tsv
```

A successful run writes one word to standard output. Check any such
word with both `python3 -O verifiers/sums.py build/207.tsv` and
`build/differences < build/207.tsv`. The JSON summary on standard
error counts trials, branches after two of the five rows, and final
lookups. Repeating a sampled prefix is possible. Neither an empty
output nor a run limit proves nonexistence.

### Reusing the first two pairs

The optional third argument to `reflect207` gives the number of trials
per batch. For example, the following run takes at most 1,100 trials.

```sh
build/reflect207 1811 1100 512 < build/207.txt > build/207.tsv
```

Each batch fixes two pairs of classes. Only their compatible rows need
to be scanned again. Choose the third row without replacement in this
list, then solve the same 65-site problem. Different batches may overlap.

The [five-row solver](../solvers/cover65.hpp) picks a first row containing
one distinguished site, then a second row containing the least uncovered
site by default. Three rows must cover the remaining 39 sites. First take the union
of all rows compatible with these two choices. If any site is missing,
discard this branch. Otherwise check for three pairwise disjoint rows.
Each has 13 sites, so disjointness suffices. The `union_hits` count
records how often the necessary union check passed.

On AVX-512 with VBMI2, for 512 through 65,536 pool entries the
solver builds a bitset for each of the 64 sites. For a first row
take the union of the twelve bitsets corresponding to its explicit
sites. Complementing this union gives exactly its compatible rows.
The solver packs their indices in increasing order in 16-bit lanes
before gathering the rows. Padding bits are set in every site column,
so the padding never selects a row. The control cases include final
indices 65,534, 65,535 and 65,536, the last using the fallback.

In the AVX-512 fallback, one scan of the row pool filters candidates for five
choices of the first row. Each choice has its own padded slice of the
scratch buffer. Processing the slices in order preserves the search
order, including a partial final batch. The solver evaluates the union
test in groups of eight choices of the second row. When there are
four through ten groups, they share a single scan of the remaining
rows. The scalar version
uses the same test. `make test` checks planted solutions in each slice,
a full union that has no exact cover and random cases with a separate
brute-force implementation. The sampled runs are
summarized in the [search log](../experiments/reflect207.jsonl).

The optional `--rare` flag changes only the second pivot. After
choosing the first row, let $m$ be the number of disjoint candidates
for the other four rows. Each has 13 of the remaining 52 sites, so
the mean frequency is $m/4$. Use the first site occurring at most
$\max(1,\lfloor m/4\rfloor-13)$ times, raising the threshold by five
if needed. If neither threshold works or the first exceeds 245,
revert to the least uncovered site. The numerical cutoffs are
heuristic. Exactly one row in every completion must cover the chosen
site. On CPUs with suitable byte operations the solver transposes
eight supports at once, accumulating one frequency per byte with
saturation at 255. All thresholds used in comparisons are at most
250, so saturation preserves the choice.

An entry with `first_seed` and `last_seed` combines a contiguous
range of completed runs, including both endpoints. For each seed
use `limit` trials and the stated batch size. Add `--dense` when
`dense` is true, `--short-centre` when `short_centres` is present
and `--rare` when `rare` is true.
The trial, branch and union counts are sums across the range.
For example, this repeats the start of the ordinary range.

```sh
build/reflect207 3000 150000 512 < build/207.txt > build/3000.tsv
```

An interrupted run without a complete summary is excluded. Counts
describe sampled prefixes, which need not be distinct.

The search succeeded at **seed `8018`, trial `40,035`** (`--rare`,
batch size 512, after 16,315,035 logged batched trials across the
campaign), producing the order-207 certificate saved in
[records/cyclic16.tsv](../records/cyclic16.tsv). Replay it directly or
via `python3 experiments/replay.py 207`:

```sh
build/reflect207 8018 40035 512 --rare < build/207.txt > build/207.tsv
```

### Why developing eleven classes did not work

Multiplication by 55 has order 11 modulo 207. It fixes the nine
multiples of 23, leaving eighteen orbits of length 11. Suppose eleven
classes came from the images of one row under this action. These
classes must each have size 13, since there is just one shorter class.
Disjointness forces the row to meet thirteen different long orbits
and no fixed site. Only five long orbits remain, yet four of the
remaining classes must still have size 13.

Run `python3 experiments/order11.py < build/207.txt` to check all 207
translations of each of the 493 bases. The minimum number of long
orbits met was **six**. Unit multipliers commute with multiplication
by 55 and permute its orbits, so varying the scale cannot improve
this minimum. This rules out this construction within the library.
The reflection search and unrestricted partitions are separate questions.

## A necessary asymmetry at 207

**Any solution at 207 has trivial affine stabilizer**, even allowing a
permutation of the classes. This concerns the partition itself. For
example, the reflection sampler only pairs up classes away from the
centre, so the result leaves that search open.

It suffices to exclude maps of prime order, since a nonidentity symmetry
has a power of prime order. The affine group has order $207\cdot132$.
Every symmetry preserves the unique 12-set and permutes fifteen 13-sets.

* For order 23 the multiplier must be 1. A nonidentity translation
  of this order has no orbit small enough for the 12-set.
* An order-11 map induces the identity modulo 9 since that affine
  group has order 54. Modulo 23 it has exactly one fixed point
  (translations there cannot have order 11). Thus there are nine
  fixed points in total. The 12-set must contain an entire 11-cycle
  inside one coset modulo 9. Its 110 directed differences would lie
  in only 22 nonzero positions.
* For order 3 the multiplier $u$ satisfies $u=1\pmod{23}$ and
  $u=1\pmod{3}$. Write the map as $f(x)=ux+t$. If $u\ne1$,
  the translation part of $f^3$ forces $3\mid t$, since
  $1+u+u^2=3\pmod 9$. Consequently
  $f^2(x)-2f(x)+x=(u-1)((u-1)x+t)=0\pmod{207}$, also true for
  $u=1$. A 3-cycle violates the Sidon condition. The fixed set is
  empty or a coset of a subgroup of size 69, which cannot accommodate
  the 132 directed differences of the 12-set.
* An involution permuting fifteen full rows fixes at least one of them.
  It has a fixed site, since 207 is odd. Translating this site to zero
  makes the involution linear, with multiplier 91, 116 or 206 by CRT.
  The following finite check rules out an invariant full row.

[The verifier](../verifiers/invariant207.cpp) takes the orbits in a
fixed order. It appends all members of each selected orbit, testing
every unordered sum as soon as its last summand appears, including
doubles. It stops a branch if even two points per unused orbit cannot
reach 13, and skips additions exceeding 13. Every invariant set is a
union of orbits, so this search includes every possible invariant
Sidon 13-set. All three searches returned empty.

| Multiplier | Orbits | Recursive calls |
|---:|---:|---:|
| 91 | 108 | 3,758,943 |
| 116 | 115 | 28,828,057 |
| 206 | 104 | 99 |

An [independent check](../experiments/affine207.py) enumerates all
affine maps of prime order and checks the 13-mark library. If $vA+h$
is fixed by $u$, then $uA+(u-1)h/v=A$. It therefore suffices to try
all offsets of $uA$ against $A$ for each library row.

```sh
make build/invariant207
build/invariant207
python3 experiments/affine207.py < build/207.txt
```

### Partial orbits of eleven full rows

In fact **at most six full classes** can come from the same
order-11 orbit. This finite exclusion uses the complete 13-mark
library. It applies even when the residual 12 points need not be Sidon.

An affine group of order 11 has a fixed site, as above. Translate that
site to zero. There is only one subgroup of order 11 in the units
modulo 207 by CRT, generated by 55. Normalize one orbit representative
to a base translated by $t$ with $0\le t<23$. Indeed the inverse
scale commutes with 55, as do translations by multiples of 23.
The representative need not be one of the classes retained.

If at least six images are disjoint, the representative avoids fixed
points and meets each long orbit at most once. Two points in one long
orbit would produce two subsets of at least six elements inside eleven
positions, forcing an overlap. Only four (zero-based library index,
offset) pairs pass this test: (13,12), (113,1), (113,10), (132,3).
Omit up to four images, identifying patterns differing by a cyclic
shift of the exponents. For $d$ omitted images, we need $4+d$ more
pairwise disjoint full rows avoiding the retained images.

| Omitted | Cases | Available rows | Largest disjoint extension | Required |
|---:|---:|---:|---:|---:|
| 0 | 4 | 0 | 0 | 4 |
| 1 | 4 | 13–16 | 2 | 5 |
| 2 | 20 | 111–161 | 4 | 6 |
| 3 | 60 | 854–1,099 | 6 | 7 |
| 4 | 120 | 4,812–5,579 | 7 | 8 |

The [enumerator](../solvers/partial11.cpp) groups all affine images by
the mask of developed classes they intersect, then takes only masks
contained in the omitted set. It searches extensions in row order,
dropping branches too small to improve the best packing. An
[independent verifier](../verifiers/partial11.py) instead intersects
the allowed translation sets for the thirteen marks of each scaled
base. It computes clique numbers in the disjointness graphs, using
greedy colouring for upper bounds. Both methods use the same input
library. For up to three omissions all [88 counts](../experiments/partial11.tsv)
agree.

With four omissions the [first search](../solvers/clique8.hpp) builds
a graph whose vertices are available rows. Two vertices are adjacent
when their rows are disjoint. For each possible first vertex, the
search renumbers its later neighbors, then intersects the sets of later
neighbors as it selects rows. It found a maximum of seven in each case.
The tables for bases [13](../experiments/seven-13.tsv),
[113](../experiments/seven-113.tsv) and [132](../experiments/seven-132.tsv)
use the bit mask of the omitted exponents of 55.

The [second search](../verifiers/seven207.cpp) generates allowed
translations directly. It chooses two disjoint rows in order, then
looks for six mutually disjoint rows among the remaining candidates.
The [driver](../experiments/checkseven.py) generates the 120 cases
independently and compares all candidate counts. The two programs agree
on the counts, totaling 624,966 across cases. The second search ruled
out eight rows in every case. Neither program needs the remaining
twelve sites to be Sidon.

To reproduce the primary results, the first command with argument 3
covers the smaller cases. Argument 4 adds the seven-image cases.
The last command checks those cases independently.

```sh
make build/partial11
build/partial11 3 < build/207.txt > build/partial11.tsv
diff experiments/partial11.tsv build/partial11.tsv
python3 verifiers/partial11.py build/partial11.tsv < build/207.txt
build/partial11 4 < build/207.txt > build/partial11-all.tsv
make crosscheckseven207
```

### Putting zero in the short class

Suppose the first two classes together cover zero and twelve opposite
pairs. Let $A$ be the 13-set. It can contain at most one opposite
pair, since any two such pairs have equal sum. When $0\in A$ it
cannot contain even one, because $0+0=0$. This is the original
construction. Otherwise it must contain exactly one opposite pair
to fit its 13 marks in twelve pairs. The 12-set is then forced to
be zero and the negatives of the other eleven marks.

For the second case, translate the midpoint of two marks to zero.
The [sampler](../solvers/reflect207.cpp) checks the forced 12-set by
differences. The [independent enumeration](../experiments/centres207.py)
tries all translations, closes under negation, adds zero and checks
the complement by sums. There are 6,409 original choices and 74 new
ones, all 6,483 supports distinct up to scaling. These counts use the
493-base library, with no claim of a partition.

```sh
python3 experiments/centres207.py < build/207.txt
build/reflect207 2100 100 512 --short-centre < build/207.txt
```

## Which involutions can preserve eight pair unions?

Suppose the sixteen classes can be paired so each of the eight unions
is invariant under the **same** affine involution. The following
finite checks show that only reflection is possible. After centring
the involution, seven pairs must be $A,-A$ and the other pair must
have one of the [6,483 central supports](#putting-zero-in-the-short-class)
up to scaling. This restriction allows a pair whose two classes are
not exchanged. In particular, the short class need not be invariant.

As in the [stabilizer argument](#a-necessary-asymmetry-at-207),
translate to make the involution linear with multiplier $u$. Write
$F$ for its fixed subgroup. We use the complete 493-base library. To
normalize a 13-set $vA+t$, scale by $v^{-1}$ then translate by an
element of $F$. Both operations commute with $u$. Thus we need only
consider $A+h$ for $0\le h<207/|F|$ as the first class of a full pair.

Call a full pair ordinary if it consists of a class and its disjoint
image. For a full class $X$, the sites $uX\setminus X$ are forced
into its partner. An ordinary pair results exactly when there are
thirteen such sites. Two computations agree on these counts, including
the choice of normalized first class.

| Multiplier | Fixed sites | Ordinary | Exceptional |
|---:|---:|---:|---:|
| 91 | 9 | 4,002 | 0 |
| 116 | 23 | 580 | 14 |
| 206 | 1 | 57,188 | 0 |

For 91, all nine fixed sites would be in the union containing the
short class. Each class can meet the subgroup in at most three points
by directed differences, so this is impossible. For 206, the result
is exactly the reflection construction. For 116, each exceptional
pair meets eight fixed sites and each individual class meets at most
five. Thus exactly **two** exceptional pairs are needed, leaving seven
fixed sites to the pair with the short class. This accounts for six
classes and 77 sites. Five ordinary pairs must cover the other 130 sites.

### Two exhaustive checks for 116

The [first search](../solvers/paired207.cpp) indexes normalized full
classes by $X\mathbin{\triangle}uX$. Two disjoint classes have invariant
union exactly when these keys agree. Matching against all affine
images gives the exceptional pairs. Scaling and translating by fixed
sites yields 10,626 distinct exceptional unions. Keep the first pair
normalized and choose any disjoint second union. There are 706 such
prefixes. For the remaining pair choose its full class $X$ from all
images, requiring at least two fixed sites and at most nine nonfixed
orbits. Its partner must contain the other fixed sites and all
$uX\setminus X$. Add whole unused two-element orbits until it has
size twelve, checking differences. There are 624 completions with
repeats, giving 300 distinct remainders. The five-row solver checked
1,962,734 projected candidate rows across them, exploring 24,037,373
two-row branches with no cover.

The [second search](../verifiers/paired207.cpp) constructs each full
partner directly by adding unused orbits to the forced sites and
checking unordered sums. It normalizes the full class paired with
the short one instead. It chooses two disjoint exceptional unions
outside this class and fills the short row using sums. This gives 78
remainders. The count differs because the first search distinguishes
the two exceptional pairs, a class in the first pair, and both
orientations of the short pair under the involution. The second
search uses the original 130 sites for each tail, successively choosing
a union covering the least unused site and filtering by disjointness.
It checked 510,165 candidate unions in total and found no cover.
Both searches use the same complete library for full classes.

```sh
make build/paired207 build/checkpaired207
build/paired207 < build/207.txt
build/checkpaired207 < build/207.txt
```

## Four disjoint triples of full classes

**A partition cannot contain four disjoint groups of three full classes
whose unions are each invariant under an order-three affine map.**
The maps may differ between groups. As in the preceding finite checks,
we use the complete 493-base library at 207.

There are two types of order-three map. A translation generates the
subgroup of shifts by multiples of 69. Any other map can be centred
at a fixed point and then generates the same group as multiplication
by 70. Indeed the two order-three units are 70 and 139, and the
offset of an order-three map with either multiplier is divisible by
69 since $1+u+u^2=3\pmod{207}$. The fixed sites of multiplication by
70 are the multiples of 3, and the other orbits are the three-point
cosets modulo 69 outside this fixed set.

### Three classes under a multiplier

For three disjoint 13-sets with invariant union under 70, order the
classes by nondecreasing numbers of fixed sites. Scale the first
class and translate it by a multiple of three so it is a base plus
0, 1 or 2. These changes commute with 70. Call the rows $A,B,C$ in
this order. A Sidon set can occupy two sites in at most one coset
modulo 69, since a double occupancy uses difference 69. Three sites
in one coset are impossible.

Consider only the moving cosets. Each coset met by exactly one of
$A,B$ forces a double occupancy by one of the three rows. Thus the
two projected supports differ in at most three positions. Also $C$
cannot introduce a new moving coset since it would need all three
sites. Its moving part is therefore forced.

The [first program](../solvers/triples207.cpp) indexes the projected
supports of affine images modulo 69. Each multiplier and offset modulo
69 has three lifts modulo 207, giving nine possibilities to check.
For every admissible $A,B$, look up the possible third rows by their
required moving projections, then test the actual sites. The
[second program](../verifiers/triples207.cpp) distinguishes singly
and doubly occupied columns before lifting. It rejects a second
column forcing a double in $C$, then uses directed differences to
complete $C$ from the forced sites by searching all unused fixed
points. Both enumerate 834 ordered normalized triples. In every
case the other two rows are exactly the two translates of $A$ by
69 and 138, so the union is invariant by translation as well. This
property is preserved on undoing the affine normalizations.

### The residual four classes

Four such disjoint unions would leave 51 sites in 17 cosets modulo
69. Three more full rows must fit in them. Their projections together
must meet all 17 cosets because the short class cannot contain an
entire coset. Normalize one full row to a base by an affine change,
which permutes the cosets. The first program pairs the remaining
two projected images before lifting and tests the 12-site complement
by sums. The second constructs disjoint lifted partners before pairing
them, closes the three rows under translation by 69, and tests the
complement by differences. Both count 144 placements with the final
two full rows unordered. **None** has a Sidon complement.

```sh
make build/triples207 build/checktriples207
build/triples207 < build/207.txt
build/checktriples207 < build/207.txt
```

### Allowing two reflection centres

Allowing two different reflection centres for the eight pair unions
does not enlarge the set of orders admitting a construction. In any
odd cyclic group, let $S$ be the union of all pairs assigned to
reflection $x\mapsto 2a-x$, with the remaining pairs assigned to
$x\mapsto 2b-x$. Then $S$ is invariant under the first reflection
by definition and under the second because its complement is.
Composition gives invariance by translation by $2(b-a)$. Since the
order is odd this implies invariance by $b-a$ as well. Translate
every class inside $S$ by $b-a$, leaving all other classes alone.
This preserves the partition, the Sidon property of each class and
all class sizes, while moving the first reflection centre to $b$.

For 207 the [single-involution classification](#which-involutions-can-preserve-eight-pair-unions)
therefore covers existence with two reflection centres too. This
argument does not align three centres in general, since the complement
of one region need no longer have a single symmetry.

### Ranking third rows

The optional `--dense` flag scores up to sixteen times the batch
size in third rows, sampled without replacement. Index all compatible
rows by the sites they touch. For each proposed third row, take
the union of the thirteen corresponding index sets. Its complement
counts the rows available on the remaining 65 sites. Rank proposals
by decreasing count, breaking ties by sampling order, and test the
first batch. The solver checks each selected count against direct
filtering and distinguishes a least frequent site in the tail.

```sh
build/reflect207 2200 1024 512 --dense < build/207.txt
```

The control scored 16,384 proposals for 1,024 actual trials. Only
actual trials belong in the trial count. Larger candidate lists can
increase both the chance of a cover and the work needed to check a
tail. A high count alone is no guarantee of a cover.

### Deleting one site at 207

In the [punctured word](../records/punctured207.tsv), ignore the
singleton G at zero. The remaining seven reflected pairs of full
classes and one pair of short classes cover all nonzero residues.
For a hole at another residue, translate all classes by that residue.
The tests below check the word independently by sums and displacements.

```sh
make library207 build/punctured207 build/differences
build/punctured207 1 190 < build/207.txt > build/punctured207.tsv
cmp records/punctured207.tsv build/punctured207.tsv
python3 -O verifiers/sums.py records/punctured207.tsv
build/differences < records/punctured207.tsv
python3 -m unittest tests.test_certificates.Checks.test_punctured207
```

The [generator](../solvers/punctured207.cpp) samples two disjoint
full supports from the same projection as the full search and tries
up to 512 distinct third choices per batch. The 64 free pairs fit
in a single machine word. Enumerate four more disjoint full supports
in increasing order. On the remaining twelve pairs, select one of each
sign pair recursively, rejecting repeated circular distances. Global
negation lets us fix the first sign. A successful choice gives one
short class and its negative. Repeat the sign search with zero included
to check for a full solution with these seven full pairs. Seed 1 gave
a punctured colouring on the 21,454th quadruple and failed the extension
test. A full solution would be emitted with sixteen labels and no G.

### How many full classes must change?

**At least seven of the fourteen full classes of this particular
punctured word must change** to colour all 207 points. The same holds
for any affine image of the word. Compare classes as sets, allowing
arbitrary relabellings.

Suppose eight full classes are preserved. There are 103 free points
and at most eight colours left. Since no Sidon class can exceed 13,
at least seven more full rows are necessary. For each of the
$\binom{14}{8}=3003$ choices, the maximum is six. Dropping both short
classes and giving up reflection symmetry still leaves this obstruction.

The [first search](../solvers/repair207.cpp) bins each affine image
of a library row by the set of full classes it meets. For each six-set
of released labels it gathers the bins indexed by subsets and computes
the clique number in the disjointness graph. The [independent
check](../verifiers/repair207.cpp) instead translates by rotating
coordinates, distributes rows to every compatible eight-set and uses
direct recursion in increasing row order on 103-bit masks. It checks
that the row counts agree for each case and that seven disjoint rows
are impossible. Six always fit by restoring the released classes.
Both use the [checked library](obstruction.md#completeness-of-the-13-mark-library-at-207).
No solution of the full problem is assumed to resemble this word.

Run `make crosscheckrepair207`. The 3,003 candidate counts range from
844 to 1,183 and sum to 3,078,024. The three columns of
`build/repair207.tsv` are the released-label mask, candidate count and
maximum packing size. Its SHA-256 digest is
`85ec5badaa16682a30cd285118b930a84ad72e420b00fdac7af90232b2d4be82`.

## Mixing two affine involutions at 207

Suppose we have eight pairs of classes. The union of each pair is
invariant under one of two affine involutions. **If at most three pairs
use the first involution, existence reduces to the single-involution
case (and no three-pair split completes at all).** This statement allows
replacing classes inside a region while preserving its set of sites. Only
a balanced four-four split (103 and 104 sites) remains open for two
distinct affine involutions.

### Aligning two affine involutions

Let $S$ be the union of the pairs assigned to the first map. Both
maps preserve $S$, since the second preserves its complement. Even
for arbitrary region sizes, the maps can be centred simultaneously
after translating the two regions' classes separately.

Indeed, in any odd cyclic group let $H$ be the subgroup of translations
preserving $S$. Every multiplier preserves $H$. The commutator of
the two maps is a translation in $H$, so their induced maps commute
modulo $H$. In the quotient take the average of the images of zero
under the identity, the two maps and their product, counted with
multiplicity. Four is invertible, and each induced map permutes these
four terms. Thus the average is fixed by both. Lift it to a site $c$.
For either map $f(x)=ux+t$ put $d=f(c)-c$. Then $d\in H$ and $ud=-d$
by involutivity. Translate all classes in its region by $-d/2\in H$.
This preserves the occupied set and conjugates $f$ to a map fixing
$c$, since its displacement there becomes $d-(1-u)d/2=0$.

Translate $c$ to zero. Equal multipliers now give the same involution.
For distinct multipliers at 207 the generated group is
$K=\{1,91,116,206\}$.

### Regions of 25, 26 and 52 sites

A 25-site region must contain zero, the only singleton orbit. Scale
its 13-set to a library row plus an offset. Take the union of all
$K$-orbits it meets and include zero. Only base 275 (zero-based),
offsets 72 and 99, gives size at most 25. Each has size exactly 25.
In both cases the other twelve points give just 75 distinct unordered
sums out of 78. No 26-site region arising from a full pair is
$K$-invariant either.

For 52 sites, classify supports up to multiplication by a unit.
We ask for each $u$ whether the region splits into two disjoint
$u$-invariant pairs of full classes. The [first program](../solvers/mixed207.cpp)
uses the [pair classification](#which-involutions-can-preserve-eight-pair-unions)
and scales the first pair, retaining every possible offset. For a
second generator $v$, two disjoint $u$-invariant supports $A,B$
have $K$-invariant union exactly when
$A\mathbin{\triangle}vA=B\mathbin{\triangle}vB$. Neither side
ever vanishes. A lookup by this key gives all candidate regions.

The [independent check](../verifiers/mixed207.cpp) generates the
exceptional pairs directly by sums, then lists the full pairs at
all positions. A $K$-orbit consists of one or two orbits under $u$.
Two disjoint pairs must partially occupy exactly the same $K$-orbits
to complete one another. Sort by that list, test disjointness within
each group and reduce the resulting supports by scaling.

| Multiplier | Full pair unions | Regions before scaling | Scale classes |
|---:|---:|---:|---:|
| 91 | 2,377,188 | 78,573 | 2,381 |
| 116 | 891,066 | 78,573 | 2,381 |
| 206 | 3,774,408 | 78,672 | 2,384 |

Both programs compare the actual sets. The same 2,381 scale classes
admit all three pairings, so replace the two pairs by a pairing for
the second map. Three regions have only the 206 pairing. The numbers
of sites outside each region fixed by 91 and 116 respectively are
$(5,15),(9,7),(7,21)$. Ordinary pairs cover no fixed sites, and
each exceptional full pair for 116 covers eight. This forces one,
zero or two exceptional pairs respectively for 116. For 91 there
are no exceptional pairs, and only the first case leaves at most
six fixed sites for the short pair.

In all cases the remaining fixed sites and the mates of singly
occupied moving orbits of the full class in the short pair are forced
into its partner. Try every such full class avoiding the region.
The first program places exceptional pairs first and fills remaining
places in the short row by circular differences. The verifier chooses
the full class first and checks unordered sums. Neither finds a
possible short pair. This rules out the three exceptional regions
without imposing any extra restrictions on the ordinary pairs.

Run `make crosscheckmixed207`. The table `build/mixed.tsv` records
a bit mask (1 for 91, 2 for 116, 4 for 206) followed by the least
binary string over all scales, with site zero at the right. SHA-256
`bfd7ae91050669ff14b766fabbc7896a4ebe5a0d89a15c899875a6f273e4566f`.

### The 51-site region

Suppose one of the two pairs in the first region includes the short
class. The 51 sites form a union of $K$-orbits. In the first program
normalize the full pair by scaling as before. To enumerate the other
pair with multiplier $u$, first choose its 13-set. The 12-set must
contain all missing mates and may otherwise contain only whole
$u$-orbits, including fixed points. Generate these using directed
differences. For this generation alone we normalize by translations
in the fixed subgroup and by units, then restore those translations
and scales before matching. This gives 2,759, 1,610 and 6,483 distinct
normalized short-pair supports for 91, 116 and 206 respectively.
The second program instead normalizes the 13-set in the short pair
by scaling, constructs the 12-set by sums, and looks up full pairs
by incomplete $K$-orbits.

The programs agree on all **17** possible regions up to scaling.

| Pairings admitted | Regions | Fixed sites outside for 91 | Fixed sites outside for 116 |
|---|---:|---:|---:|
| All three | 12 | 8 | 8 |
| 206 only | 4 | 6 | 10 |
| 116 only | 1 | 6 | 22 |

The first twelve allow re-pairing. For the next four the second map
cannot be 91 because no full pair for 91 covers a fixed site. It
cannot be 116 because ten is not divisible by eight. For the last
region 91 is again excluded. This leaves six ordinary reflected pairs
to test, with 78 sites after projection.

The first search lists 76,722 projected rows. It tries the 12,683
containing the least free site and invokes the five-row solver on
each tail. They have 72,456,260 rows in total, with no cover. The
second search chooses the largest free site divisible by nine. The
action of 91 fixes this opposite pair and preserves the region, so
it suffices to try the lesser of each first row and its image.
The resulting 6,006 tails have 34,676,952 candidate rows. Choose
a row covering the largest remaining site and another covering
the least uncovered site. Direct filtering finds no three disjoint
rows to complete any such choice. Thus no exceptional 51-site region
extends to a solution with the other map.

Run `make crosscheckshort207`. The output table `build/mixed-short.tsv`
uses the same format as the 52-site table. SHA-256
`5781e19438f278e4ac2443df4addcca8529d55d749e625189db8c051d972addd`.

### Regions of 78 and 77 sites

For three minority pairs, the region $S$ is a $K$-invariant union of
either three full pairs (78 sites) or two full pairs and the short pair
(77 sites). Project $\mathbb Z/207$ onto the 60 orbits of $K$,
distinguishing the two $u$-halves of each orbit split by $u$. Three
disjoint pairs form a $K$-invariant union if and only if every partial
orbit of one pair is completed by the opposite half of another.

The [first enumerator](../verifiers/threepairs207.cpp) builds
bit-sliced majority filters over the partial orbits of a normalized
anchor (the pair with the most partial orbits for 78 sites, or the
unique short pair constructed by unordered sums for 77 sites) and hashes
the third pair. The [independent CRT verifier](../solvers/threepairs207.cpp)
encodes CRT sign coordinates directly, generates short pairs by directed
differences, and scans blocks of second pairs without bit-sliced
majority tables. Both programs agree on every saved table up to unit
scaling:

| Region size | 91 | 116 | 206 | Distinct scale classes | Tables |
|---:|---:|---:|---:|---:|---|
| 78 (three full) | 10 | 0 | 50 | 57 (3 shared by 91 and 206) | `experiments/three-{91,116,206}.txt` |
| 77 (two full + short) | 5 | 0 | 41 | 42 (4 shared by 91 and 206) | `experiments/short-{91,116,206}.txt` |

For every distinct region and every multiplier $u\in\{91,116,206\}$
(171 cases at 78 sites and 126 cases at 77 sites), the
[primary complement solver](../solvers/fivepairs207.cpp) (directed
differences, least-site recursion) and the
[independent verifier](../verifiers/fivepairs207.cpp) (unordered sums,
minimum-remaining-values pivoting, union pruning, and hash lookup for
the final pair) find **no** five-pair completion. All 126 rows at 77
sites match byte-for-byte (`15ec6d8d18518d2e0c6666a354c4c9c79c522bb720eaad5edfbcd2104e753b2c`),
and all 171 full-candidate counts at 78 sites match identically (primary
digest `e0ca4871b8530c61171f5c7c8c80f2381b67a9ba56f16e66ce0be67e222bafc4`;
the verifier deduplicates the 2,443,980 expanded `u=116` short pairs to
2,442,462 distinct supports).

```sh
make library207 build/threepairs207 build/checkthreepairs207 build/fivepairs207 build/checkfivepairs207
build/threepairs207 --test
for u in 116 91 206; do
  build/threepairs207 "$u" < build/207.txt > "build/three-$u.txt"
  cmp "build/three-$u.txt" "experiments/three-$u.txt"
  build/checkthreepairs207 "$u" "experiments/three-$u.txt" < build/207.txt
  build/threepairs207 "$u" --short < build/207.txt > "build/short-$u.txt"
  cmp "build/short-$u.txt" "experiments/short-$u.txt"
  build/checkthreepairs207 "$u" "experiments/short-$u.txt" --short < build/207.txt
done
build/fivepairs207 experiments/three-{91,116,206}.txt < build/207.txt > build/five.tsv
build/checkfivepairs207 experiments/three-{91,116,206}.txt < build/207.txt > build/checkfive.tsv
build/fivepairs207 experiments/short-{91,116,206}.txt < build/207.txt > build/five-short.tsv
build/checkfivepairs207 experiments/short-{91,116,206}.txt < build/207.txt > build/checkfive-short.tsv
cmp build/five-short.tsv build/checkfive-short.tsv
```

