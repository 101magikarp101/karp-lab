# Sixteen colours on cyclic groups

The parameter $M(16)$ is the first positive order that needs more than
sixteen Sidon classes. Colourability at a larger order does not imply
colourability at a smaller order. Run `make verify16` to check each
modulus in the claimed range by sums and again by displacements.

## How to read the constructions

The [words](../records/cyclic16.tsv) give one colour per residue starting
at zero. Each line can be checked without the search code. The
[search log](../experiments/cyclic16.jsonl) records the choices used to
find the words. There are two constructions.

### Translations

For a divisor $g$ of both the order $n$ and the number of colours, use
translation by $p=n/g$. A Sidon row with distinct residues modulo $p$
has $g$ disjoint translates. They cover every site above its projected
residues. An exact cover of the $p$ residues by $16/g$ projected rows
therefore lifts to a colouring. At 184, 188 and 192 we used $g=4$.

### Reflections

Use $f(x)=-x$ at odd orders and $f(x)=1-x$ at even orders. Sample three or four
pairs of classes before searching for the remaining pairs. A typical
pair consists of a Sidon row $A$ and $f(A)$, with no overlap.

At odd orders the fixed point 0 needs special treatment. Choose the first
row to contain 0 and no two distinct opposite points. The second class
is $f(A) \setminus \{0\}$. Deleting the centre preserves the Sidon
property, and the two classes cover a union of whole orbits. The remaining
sites now come in free pairs at both odd and even orders.

In the log, `period = 0` indicates reflection. The `core` string fixes the
initial classes and uses dots for uncoloured sites. The solver projects
each remaining legal row to the pairs it meets, rejecting any row that
uses a pair twice. Each selected row and its reflection then fill exactly
those pairs.

## Replaying a search

Build the programs with `make`, then choose one or more saved orders.

```sh
python3 experiments/replay.py 155 181 184 193
```

The replay starts from the saved core for reflections. It regenerates the
affine libraries, repeats the quotient search, compares the work counts
and requires an exact match to the saved word. Use GNU C++20 with
libstdc++ for the same shuffle order. Verification of the words is
independent of this ordering.

The two entries in `profile` count the rows of length `size` and
`size - 1` in the quotient. The library limit is `base_cap`, with
`short_cap` overriding it for the shorter rows when present. Zero means
no limit. The two counts in `eligible` include repeated projections.
A failed search in any of these restricted families gives no lower bound
on the number of colours needed.

### Fixing the first translated row

At 200 and 208 we again used groups of four translations. With
`--anchor` the solver takes the first row directly from the library.
If a cover uses an affine image $uA+t$, the inverse affine map sends
this row back to $A$ and permutes the translation cosets. The other rows
are still affine images of their respective bases. For each such first
row we can discard duplicate projected supports before searching the
remaining sites. The replay selects this option for `anchored` entries.
