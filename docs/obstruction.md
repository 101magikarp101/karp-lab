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
