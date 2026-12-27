# A finite obstruction at 181

This is a replay of a consequence of D. M. Gordon's [spectrum for 13-mark modular rulers, §III](https://arxiv.org/abs/2408.16721), included to make a cyclic upper bound independently checkable. No reliance on the unpublished details of the old search is needed.

Run `make build/prime_obstruction && build/prime_obstruction 181 13`. The last JSON line must say `full_domain: true` and `result: empty`. If a fourth command line argument is supplied the program checks only the specified third mark and cannot certify the whole obstruction. See [the replay log](../experiments/prime181.jsonl) for node counts. CPU time is incidental.

For prime $p\ge 5$ any ordered pair of distinct marks can be mapped to $0,1$ by an invertible affine transformation. This preserves sum equalities. Consider the least representative $e$ in $\{2,\ldots,p-1\}$ obtainable for **any** third mark, over all ordered triples of the set. The value 2 would give a three-term progression. Exchanging the first two marks replaces $e$ by $p+1-e$, so it suffices to try $3\le e\le(p+1)/2$. The whole set can be put in increasing order starting $0,1,e$.

For a trial $e$, ban a triple if any ordering normalizes to $(0,1,b)$ with $2\le b<e$. To compute this, for each $z$ take $t=(0,1,z)$ and try all six permutations $i,j,k$. Test
$$t_i + (t_j-t_i)b \equiv t_k \pmod p.$$
For each rejected $z$ store $i+(j-i)z$ as forbidden for every pair of distinct residues $i,j$. This removes progressions as well as the symmetry exclusions. If $e$ itself is rejected skip the trial.

At each partial set $X$ consider only larger marks individually compatible with $X$. For $X=\{0,1,e\}$ a fourth mark $x>e$ must pass the triple tests and avoid $x=e+1$, $x+e=1$ modulo $p$. The other pair equality $x+1=e$ is impossible. After choosing $x$, a surviving $y>x$ is excluded if

* $x,y,a$ is banned for some $a\in X$, or
* $x+y=a+b$ or $y-x=a-b$ for distinct $a,b\in X$.

This list exhausts collisions involving *both* new marks. A common summand cancels, a three-mark collision is a progression, and equal doubles of distinct marks are impossible for odd $p$. Every other four-mark collision is one of the two equations. The code tracks distinct-pair sums $S$ and directed differences $D$, represented in two consecutive periods. Reading $p$ bits starting at $x$ and $p-x$ produces $S-x$ and $D+x$. Spare bits are ignored by intersecting with the candidate mask. If too few candidates remain, no sorted completion is possible. The search adds each remaining candidate in order, stopping at a witness or exhausting all trials.

At $p=181$ no 13-set survives. A larger set would contain one. Fifteen sets of size at most twelve cover at most 180 residues, so $M(15)\le181$. This argument alone says nothing about constructing partitions for smaller orders.

## Independent check by circular distances

Run `make crosscheck181` to repeat the [second search](../verifiers/distances.cpp).
It uses three cases and never computes a list of pair sums or minimizes a
third mark. Its [log](../experiments/distances181.jsonl) counts recursive
calls at prefix sizes 2 through 12. The CPU times are cumulative.

For distinct residues define the circular distance by

$$
d(a,b)=\min(|a-b|, p-|a-b|).
$$

Each unordered pair contributes the two directed differences $d$ and $p-d$.
They are distinct for odd $p$, so the Sidon condition is equivalent to using
each distance at most once.

For $t=3,4$, call an affine image of $\{0,1,t\}$ a triple of type $t$.
The following cases exhaust all sets of at least three marks.

1. If the set has a triple of type 3, normalize it to $0,1,3$.
2. Otherwise, if it has a triple of type 4, normalize it to $0,1,4$ and
   exclude all triples of type 3.
3. Otherwise normalize any two marks to $0,1$ and exclude both types of
   triple. This case has `forced = 0` in the log.

In the first two cases, the forced mark is the next smallest one. A mark
at 2 would repeat a distance, and in the second case 3 is forbidden.
The normalization is valid over a prime field. It preserves equality of
differences up to sign and preserves both triple types.

At a prefix $X$, each candidate $y$ is individually legal. Store its set
of distances to $X$ as $D_y$. After choosing $x$, keep a later $y$ exactly
when $D_x$ and $D_y$ are disjoint, $d(x,y)$ is absent from both and from
the old distances, and no forbidden triple contains $x,y$ and a point of
$X$. These checks cover every new pair of equal distances and every newly
completed triple. Update $D_y$ by inserting $d(x,y)$. Branches with too
few candidates cannot reach the target size.

All three cases were empty at 181 for 13 marks. As a further check, the
first two cases agree at every prefix size from 3 onward with the
corresponding branches of the minimum-third search.

## Fourteen marks at 207 and 209

The [affine enumerator](../solvers/modular.cpp) found no 14-mark set
at either order. See the [two summaries](../experiments/obstructions16.jsonl).
These runs reproduce exclusions in the published spectrum. To replay them,
run the following commands after `make`.

```sh
build/modular 207 14 0
build/modular 209 14 0
```

The last argument removes the orbit limit. In both summaries, `raw` is
zero, `stopped_early` is false and `all_have_unit_by_count` is true.
Indeed, a 14-mark Sidon set has 182 distinct nonzero directed differences.
Only 74 nonzero residues at 207 and 28 at 209 are nonunits. Thus some
ordered pair can be mapped to 0 and 1 by an invertible affine map.
The enumerator minimizes the third mark over all such pairs. It excludes
progressions with any step and excludes earlier triple types only under
unit multipliers. The least normalized third mark of a valid set therefore
survives these exclusions.

For an independent check, the circular-distance verifier accepts
`--units` at odd orders up to 255. It rejects parameters where the count
does not guarantee a unit difference. In the three cases above, triple
types use only unit multipliers, and the last case chooses a pair with a
unit difference. The distance test itself needs only odd order. Small
composite controls are in `make test`.

Both full runs completed with `result: empty` after exhausting cases
`3`, `4` and `0` in order:

- Order 209 ([log](../experiments/distances209.jsonl)): 286.21 CPU
  seconds total (`251.13`, `263.62`, `286.21` cumulative across the
  three cases). This independently certifies $M(16) \le 209$ without
  relying on the published spectrum.
- Order 207 ([log](../experiments/distances207.jsonl)): 310.03 CPU
  seconds total (`213.37`, `235.40`, `310.03` cumulative). Together with
  `build/modular 207 14 0`, this independently confirms that any
  16-colour partition at 207 must use fifteen 13-sets and one 12-set.

To replay either check from the repository root, run `make crosscheck209`
or `make crosscheck207`, or invoke the binary directly:

```sh
build/distances 209 14 --units
build/distances 207 14 --units
```

For each order, check that the three cases ran in order `3`, `4`, `0`
and that the final line reports the requested order, 14 marks, an empty
witness and result `empty`.

## Completeness of the 13-mark library at 207

Run `make crosschecklibrary207` to repeat the circular-distance search
with 13 marks and list **all** its witnesses. The same unit argument
applies because $13 \cdot 12 = 156 > 74$. The three normalized cases
gave 2,883, 17 and 0 witnesses, respectively. The
[search summary](../experiments/distance-rows207.jsonl) counts nodes
at depths 2 through 12. A witness here represents a set in the chosen
coordinates. Different witnesses can belong to one affine orbit.

The [comparison script](../experiments/library207.py) checks the sums
of every witness and every stored row. For each unit scale, it translates
each image point to zero whenever the result contains 1 as well. The
lexicographically least sorted image from these choices is a canonical
representative. These images suffice because every row has a unit
difference. The 2,900 witnesses give exactly the 493 distinct rows
of the [saved library](../experiments/library207.txt) after normalization.
This independently confirms completeness of the library used by the
[structural checks at 207](cyclic16.md#a-necessary-asymmetry-at-207).
