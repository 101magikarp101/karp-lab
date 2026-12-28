# Research landscape and priorities

**Selection snapshot, 27 December 2026 UTC, before running searches.** This document freezes the initial comparison. Later discoveries go in [RESULTS.md](RESULTS.md) and the [journal](JOURNAL.md). See [the source audit](research/SOURCES.md) for access limits. A literature claim below is attributed, even when a paper calls its result exact. Verification by this project is a separate question.

## What survived screening

Three different optimization problems can use the same small certificates. Write [n] for 1 through n. A Sidon set in an additive group or the integers has all unordered two-term sums distinct, **including doubles**. Equivalently, the differences of ordered pairs of distinct elements never repeat. A partition needs this property within each class. A difference triangle set, further down the list, imposes a different requirement across rows.

* The cyclic threshold is the **first bad modulus**. It is essential to check all smaller moduli. Tiny changes in arithmetic can destroy a partition. In contrast an interval colouring restricts to every shorter interval.
* The interval threshold permits different class sizes. Disjoint rulers prescribe equal sizes and permit holes. Even a partition of a longer interval can fail to give the required packing.
* These are finite additive combinatorics problems. [Erdős 530](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/530.lean) asks about arbitrary real hosts and asymptotic guarantees. A finite interval example does not resolve it.

Search included original papers, author tables, arXiv full text and phrase searches, Crossref titles, DataCite (including recent Zenodo metadata), Hexagon, GitHub descriptions and READMEs, OEIS, [Tao's optimization tracker](https://github.com/teorth/optimizationproblems) and the requested portals. Especially useful searches paired “Sidon-Ramsey”, “Sidon-partitions”, “modular Golomb”, “disjoint Golomb” with authors, H(9,12), H(11,13), SR(12) and SR(15). Other probes included “mixed binary/ternary”, “perfect sequence covering arrays”, “Houghten”, “difference triangle sets”, “packing arrays”, “postage stamp problem”, “suitable permutations” and “non-overlapping codes”. These indexes have different coverage. Some sites returned 403, some repository queries were rate-limited, and Zenodo metadata via DataCite was readable where file access failed. An unsuccessful search is weak negative evidence.

## Triage

Scores are judgements on a 1–5 scale. N rewards a less contested or genuinely different opportunity, I mathematical interest, P chance of an improvement in this environment, V independent verification and G potential to generalize. Total = 6N + 5I + 5P + 3V + G, out of 100. Work estimates below are initial budgets, not predicted runtimes to solution. Assume four CPU equivalents and 32 GiB, no cluster. **Open** means a gap in the best sources located, not a guarantee of priority. For every row the success criterion is a strict improvement to the stated best bound in the indicated direction, or an exact value. No new lower bound is inferred from a failed upper search.

| Rank | Target | N | I | P | V | G | Score |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | Modular Sidon–Ramsey, r = 15 | 4 | 5 | 5 | 5 | 5 | 94 |
| 2 | Disjoint rulers H(9,12) | 4 | 4 | 5 | 5 | 5 | 89 |
| 3 | Interval Sidon–Ramsey, k = 12 | 3 | 5 | 5 | 5 | 5 | 88 |
| 4 | Regular disjoint rulers H(11,13) | 4 | 5 | 3 | 5 | 4 | 83 |
| 5 | Mixed Hamming codes N(4,9,8) | 4 | 4 | 3 | 5 | 5 | 79 |
| 6 | Projective 4-arcs over F₁₃ | 3 | 5 | 3 | 5 | 4 | 77 |
| 7 | Rainbow windows in Singer partitions | 4 | 5 | 2 | 4 | 5 | 76 |
| 8 | Edit code E₃(7,4) | 3 | 4 | 3 | 4 | 4 | 69 |
| 9 | Perfect sequence arrays, g(17,4) | 2 | 4 | 3 | 5 | 5 | 67 |
| 10 | Degree 7 and diameter 3 | 2 | 4 | 3 | 5 | 4 | 66 |
| 11 | Covering designs C(16,8,5) | 2 | 4 | 3 | 5 | 3 | 65 |
| 12 | Difference triangles m(15,5) | 2 | 3 | 3 | 5 | 4 | 61 |
| 13 | Zarankiewicz z(18,18,4,4) | 2 | 4 | 2 | 5 | 4 | 61 |
| 14 | Weak Schur WS(5) | 2 | 5 | 1 | 5 | 4 | 61 |
| 15 | Covering code K₅(7,3) | 1 | 4 | 3 | 5 | 4 | 60 |
| 16 | Book Ramsey R(B₅,B₂₀) | 2 | 4 | 2 | 4 | 4 | 58 |
| 17 | Superpermutation n = 7 | 1 | 5 | 1 | 5 | 4 | 55 |
| 18 | Sorting network size S(16) | 1 | 5 | 1 | 5 | 4 | 55 |
| 19 | No three in line, n = 75 | 1 | 4 | 1 | 5 | 3 | 49 |
| 20 | Heilbronn square, n = 11 | 1 | 4 | 1 | 4 | 3 | 46 |

### Evidence conventions

Unless explicitly flagged below I found no direct evidence in the screened sources of a *commercial lab project* on that precise target. That code applies to each row and is not evidence of absence. Using a lab's model in an independent project is different from lab sponsorship. A bare contributor name does not imply AI use. The [AlphaEvolve notebook](https://github.com/google-deepmind/alphaevolve_results) omits unsuccessful attempts. [Rosin 2025](https://arxiv.org/abs/2501.17725), Table 3, includes many design families. [EinsteinArena](https://einsteinarena.com/) is an active agent competition. A nearby result in any of these is not automatically an exact-target attempt.

**Data conventions.** L means the linked Leaps history supplies references and links to certificates under [daniel-munro/leaps-in-bounds](https://github.com/daniel-munro/leaps-in-bounds) (repository MIT, individual sources may differ). U means public to read, no redistribution license verified for the needed data or code. In particular visibility of a paper does not license its code. No external search or verification programs executed. Where arithmetic is elementary, implement both checks from definitions.

## Candidates and decision rationale

### 1. First non-partitionable cyclic group for 15 colours

Minimize m such that Z/mZ cannot be split into at most 15 Sidon sets. **Open in this scan, 155–181 by combination.** [Delgado Ordóñez 2022](https://repositorio.unicauca.edu.co/xmlui/handle/123456789/6872), Tables 5.3–5.4, gave upper 211 and computed small lower bounds with MATLAB and Sage. See also [Delgado et al. 2023](https://doi.org/10.1016/j.procs.2023.08.237). [Yang, 24 Dec 2026](https://hexagonmath.org/2612.07030v1), Thm 3 and App A, gives ≤14-colour witnesses at all orders 1–154. [Gordon 2025](https://arxiv.org/abs/2408.16721), §III, gives the order-13 modular ruler spectrum {168,183} ∪ [193,∞). Thus 181 needs more than 15 classes of size at most 12. Neither deduction is a new search result.

Yang reports AI assistance, affine and lift techniques and a full census at **14**. I did not locate a corresponding 15-colour census. At order 179 there are 15^179 assignments before symmetry. Generate modular rulers by cyclic gaps and forbidden differences, then pack affine images using small quotients, with a general exact-cover tail. Give this 10–40 CPU-hours if warranted. Seek a continuous range starting at 155, ideally to 180, and independently exclude 13 marks at 181. Two quadratic checks suffice per partition. The upper obstruction can also be audited by canonical augmentation. Yang's article including the appendix is CC BY 4.0, supplemental code terms U. Gordon gives the canonicity method, U. A full threshold is substantially more informative than a single colourable modulus.

### 2. Packing nine disjoint twelve-mark rulers

Minimize n with nine disjoint 12-element Sidon subsets of [n]. **Open, 109–115.** [Xiu, Fan and Liang 2014](https://arxiv.org/abs/1405.4535), Tables II and IV, supply 115 by extending smaller packs. [Shmalo, Dec 2026](https://doi.org/10.5281/zenodo.25183403), [source and independent checks](https://github.com/yspennstate/nine-sidon-sets-do-not-partition-1-108), explicitly asks for the value. His AI-assisted low-weight clique exclusion at 108 leaves the punctured case open. The same endpoint follows from the stronger recent nine-colour interval result. Data and code U.

At 108 the paper counts 1,213,118 possible rows, giving over 10^47 unordered nine-row choices before compatibility. Order compatible rows by centrality, charge the residual point budget for holes and dynamically branch on cheap witnesses. Seek a packing at 114 or less, or an exclusion at 109 or above. A construction needs only 594 positive differences and point occupancy. A negative result needs independent exhaustion. Budget 5–30 CPU-hours. Valuable test of whether exact cover methods extend to incomplete packings.

### 3. Twelve-colour interval Sidon–Ramsey number

Minimize n such that [n] cannot be split into at most 12 Sidon sets. **Open, 157–185 as a working comparison.** [Roldán-Pensado, Raggi and Garibay (RRG), 10 Dec 2026](https://arxiv.org/abs/2611.41715v2) give 155–185, using local repair and enumerated maximal classes. [Shao, Ahangar and Rao, 22 Dec](https://doi.org/10.5281/zenodo.25508474) announce a length-156 partition in a disjoint-ruler deposit. Check its dimensions before relying on the claim. [Frazier, 27 Dec](https://github.com/zfrzr/certified-combinatorics/tree/sidon-ramsey/v1/projects/sidon-ramsey) predicts 168 by a first-moment estimate. His 11-colour exclusion used 2,943 CPU-hours. Both his work and Yang's on fewer colours involve AI. RRG's [programs and partitions](https://github.com/mraggi/sidon-ramsey-verification) are MIT, Frazier code Apache 2.0 and data CC BY 4.0, Shao et al. dataset CC BY 4.0 per DataCite.

At 164, 12^164 colourings reduce under reflection to six signed classes on 82 pairs. Complete the last two with a signed split search. For upper bounds, target rare high-cardinality colour classes before trying to tile the rest. Aim for [157] or longer or an exclusion below 185. Check sums and differences in milliseconds. Budget 10–40 CPU-hours. Closing a gap between a plausible probabilistic threshold and actual partitions would inform other multicolour packing problems.

### 4. Regularity at eleven 13-mark rulers

Same H as #2. **Open comparison 143–148**, [Xiu et al., Table II](https://arxiv.org/abs/1405.4535) and [Xu et al. 2024, Conjecture 5](https://arxiv.org/abs/2409.14409). This is the equality H(I,I+2)=I(I+2) at I=11. Shao et al.'s 156 partition targets the neighbouring case. Frazier's [143 partition](https://github.com/zfrzr/certified-combinatorics/blob/main/projects/sidon-ramsey/scripts/witness/found_n143_k11.txt) has four 14s, four 13s, two 12s and an 11. Its total is right but sizes are wrong. Credits and licenses as #2–3. Recent independent AI work on arbitrary-host counterexamples concerns Conjecture 1.

There are 143! / ((13!)^11 11!) equal-size partitions. A reflection-invariant 13-set is impossible because two mirrored pairs repeat a sum. Start with a small asymmetric core and add reflected pairs, or rebuild cheap rows in a near-solution. Allow 5–20 CPU-hours. A 143 packing both proves optimality by counting and settles this case of the regularity conjecture. Verify 858 differences and disjointness.

### 5. Mixed binary/ternary Hamming packing

Maximize the size N(4,9,8) in {0,1}^4 × {0,1,2}^9 with pairwise Hamming distance ≥8. **Open, 24–26**, [Brouwer, d=8](https://aeb.win.tue.nl/codes/23codes.html) including Pedro fdez's 12 Apr 2011 witness, table with updates 21 Dec 2026. [Brouwer et al. 1998](https://doi.org/10.1109/18.651001) and [Litjens 2018](https://arxiv.org/abs/1606.06930) give the LP/SDP background. Public table and witness U. [Meadows](https://github.com/TheBenMeadows/code-table-search) uses orbit search (AGPL-3.0-only), and [independent AI search](https://github.com/AlexOnGidhup/improved-code-bounds) targeted other mixed cells. No reliable exact-target AI attribution.

Choosing 25 of 314,928 words is too large. Instead enumerate coordinate count profiles and use parity of total binary distances alongside integer moment constraints. A short dual inequality or 25-word code is ideal. Allow 6–24 CPU-hours. Verify pairs or every profile in a rational certificate. Useful across mixed alphabets.

### 6. Four points per line in PG(2,13)

Maximize the size of a point set meeting every line in ≤4 points. **Open, 38–40**, [Ball, 14 Dec 2026](https://web.mat.upc.edu/simeon.michael.ball/codebounds.html), Daskalov data U. [RO-BURa, 26 Dec](https://github.com/RO-BURa/arcs-pg2-13) still lists the gap after AI-assisted line-count searches for other r. This is the projective case, with no repeated columns. Among C(183,39) sets, exploit secant histograms and force a four-secant as line at infinity. Try direction-by-direction finite-field consistency before integer search, 10–40 CPU-hours. A witness needs only 183 dot-product counts and canonical point checks. Exclusion needs a replayable exhaustive proof. Useful duality with blocking sets and projective codes.

### 7. Rainbow windows in the Singer construction

For prime powers q, maximize the length of a rainbow arithmetic progression of unit step modulo q²+q+1 over all invertible affine images of a Singer pencil partition (choose the colour of the common point freely). Seek a **uniform** guarantee better than the largest m with m(m−1)≤2q. Exact general optimum unknown. [RRG §3.3 and Appendix B](https://arxiv.org/abs/2611.41715v2), 10 Dec, enumerated windows to q=64 and gave this counting theorem. Its payoff is SR(q+1) ≥ q²+q+2+m. Public examples and verifier MIT. Related individual Sidon work does not settle this rainbow question.

A fixed pencil has vφ(v) tests, v=q²+q+1, practical to sample in minutes for small q. Relate a collision to a secant through the observer, use repeated incidences to recover slack in the union bound. Allocate up to a working day of proof work only if a structural gain emerges. A universal improvement needs a proof, not a collection of longer windows. More significant than extending a table by a few q.

### 8. Short ternary edit codes

Maximize a set of length-7 ternary strings with pairwise unit-cost Levenshtein distance ≥4. Insertions, deletions **and substitutions** count. **Open comparison 22–24** in [Yeung's 5 Dec 2026 table](https://abrahamyeung.com/edit-codes/), improving [Houghten](https://www.cosc.brocku.ca/~shoughten/ternaryedit.html). [Yeung's workshop project](https://github.com/Abraham-y/coding-agents-coding-theory) supplies the 22 words and independent agent work on precisely this cell, MIT. [Aletheia, 14 Dec](https://github.com/0100001001101111/aletheia-23-edit-code-records) reports 25 for *variable* length. Beware later deposits without per-cell metadata.

There are 2,187 vertices, up to C(2187,23) choices. Use exact clique search after quotienting reversal and alphabet permutations, with prefix and suffix bounds and a 6–24 CPU-hour cap. A 23-word certificate takes 253 dynamic programs or breadth-first edit balls. A tight upper bound needs an exhaustion trace. A small example with enough asymmetry to test stronger branching.

### 9. Perfect sequence covering arrays

Minimize λ for a multiset of 24λ permutations of 17 symbols in which each ordered quadruple is a subsequence exactly λ times. **Open, best upper located 340**, [Zhang, 25 Dec 2026](https://doi.org/10.5281/zenodo.25632535), via semilinear cross-ratios. [Gentle and Wanless](https://arxiv.org/abs/2202.01960) use symbol distribution constraints and permutation groups. Zhang describes AI-assisted verification and provides Lean and Python archives, terms U. [SCAForge](https://github.com/guilhermefsilveira/Sequence-Covering-Arrays) (MIT) optimizes non-perfect coverage, a different objective.

There are 17! possible rows. Search unions of cosets of a smaller subgroup using exact orbit histograms and integer feasibility, 4–24 CPU-hours. Evaluate 2,380 unordered quadruples per row to verify. Better group constructions transfer by deleting symbols. Heavy recent effort reduces priority.

### 10. Degree–diameter

Maximize order of a simple undirected graph with maximum degree 7 and diameter ≤3. **Open, 184–300**, [L, Engøy, 22 Dec 2026](https://leapsinbounds.org/constants/degree-diameter-7-3/). The upper bound uses Bannai and Ito (1981). Existing graph certificates, recent independent record activity and [coldcase](https://github.com/Mapika/coldcase) family work. No inference of AI use from an author name. Raw 2^17020 graphs at 185. Search voltage lifts with edge swaps minimizing unreachable ordered pairs, 5–25 CPU-hours. Verify degree and distances by all-source BFS in milliseconds. Applications to communication networks. The large gap gives little indication of how near the frontier a random construction can get.

### 11. Covering designs

Minimize the number of 8-subsets of [16] covering all 5-subsets by inclusion. **Open, 104–114**, [L, BIOS × Delirium Research Lab, 26 Dec 2026](https://leapsinbounds.org/constants/covering-design-16-8-5/). Earlier 115 by Jurcovich, May 2006, archived via [Gordon](https://dmgordon.org/covering-designs/). The long plateau ended yesterday. Direct institutional competition, funding and AI attribution unclear. C(12870,113) choices. Freeze low-excess five-sets and unfreeze connected components of surplus blocks for integer repair. Budget 3–20 CPU-hours. Verify by a 4,368-bit union. Transfers to other covering designs, with many competing December construction deposits.

### 12. Difference triangles

Minimize the largest last mark among fifteen increasing six-mark rulers starting at 0, with **all 225 distances distinct across all rows**. **Open, upper 246**, [fly-ctrl, 18 Dec 2026](https://github.com/fly-ctrl/difference-triangle-bounds/blob/main/finite/paper.pdf) versus 249 in its [comparison paper](https://doi.org/10.1002/jcd.22009). Simple counting gives 225 as a floor, not claimed best. Repository declares original certificates CC0, text CC BY 4.0, checker MIT. Neighbouring five-mark cases have multiple recent AI-assisted efforts, plus [FPGA work](https://arxiv.org/abs/2502.19517). Exact lab attribution unclear.

At 245 there are C(245,5) raw rows. First distribute outer four marks as in the paper, then reassign interiors via constrained exact cover with a small allowed hole set. Budget 6–30 CPU-hours. Verify by 225 insertions. Interest lies in whether the boundary pattern predicts feasible interior matchings.

### 13. Balanced Zarankiewicz problem

Maximize ones in an 18×18 binary matrix containing no all-one 4×4 submatrix. **Open, 196–204**, [L, Dawood 23 Dec and Tessera868 24 Dec 2026](https://leapsinbounds.org/constants/zarankiewicz-18-4/). Same-instance contributions in quick succession. [Davies's tables](https://github.com/jasondavies/zarankiewicz-numbers) concern 3×3, so do not transfer values. Use degree profile and intersection convexity cuts on 2^324 matrices, anneal row-column trades after fixing near-balanced degrees. Budget 3–20 CPU-hours. Check C(18,4)=3,060 row intersections by bit operations. Useful benchmark for bipartite extremal graph theory, intense competition.

### 14. Fifth weak Schur number

Maximize n admitting a five-colouring of [n] with no monochromatic x+y=z for distinct positive x,y. **Open, 207–649**, [L, Rowley 29 Aug 2025 and Li 14 Dec 2026](https://leapsinbounds.org/constants/weak-schur-5/), [OEIS A072842](https://oeis.org/A072842) CC BY-SA 4.0. Upper work uses shifted templates. Recent certificate contributors include Shelk-dev. Related corporate and independent work on larger colour counts does not establish the same competition at five. 5^208 assignments. Try SAT on rearrangements of low-defect sum-free blocks, then remove the template assumption. Budget 10–40 CPU-hours, low odds. Verify by all pairs. The small colour count is significant even for a single extra integer.

### 15. Five-ary covering codes

Minimize the number of radius-3 Hamming balls covering all 5^7 words. **Open, 38–95**, [L, Zhu (ZJUVAI), 26 Dec 2026](https://leapsinbounds.org/constants/covering-code-5-7-3/). Lower source Haas, Halupczok and Schlage-Puchta (2009). [Marosi v3](https://arxiv.org/html/2608.19872v3), [coldcore](https://github.com/Mapika/coldcore) and the [independent agent swarm](https://github.com/AlexOnGidhup/improved-code-bounds) demonstrate real competition, including AI work on this cell. Use L data, do not assume identical terms for GPU software. Among C(78125,94) choices try affine-orbit seeds with asymmetric residual fibre repair, 2–12 CPU-hours. Check every word against every centre. The separable counting technique generalizes but straight repetition is unattractive.

### 16. Asymmetric book Ramsey number

Find the least N forcing a red book with five pages or a blue book with twenty in every two-colouring of K_N. A page is a triangle on a common edge. **Open, 49–50**, [L, laserbear 25 Dec 2026](https://leapsinbounds.org/constants/book-ramsey-5-20/). The deciding graph has 49 vertices and 2^1176 edge assignments. Use the existing common-neighbour counting and verified bounds to enumerate degree profiles, seek two-block circulants with asymmetric edge repairs. Budget 8–40 CPU-hours. Verify by pairwise neighbourhood intersections or certified SAT refutation. Exact closure matters. Multiple December contributors target this family and the deciding case has just advanced.

### 17. Shortest superpermutation on seven symbols

Minimize the length of a word containing every permutation as a **contiguous** substring. **Open, 5900–5905**, [Almanac, Halfar 2026 and Teodorescu 17 Aug 2026](https://superpermutations.com/n/7). Public word W-0021 and formal lower bound links, U for word reuse. A major human and agent search ecosystem, with continued record turnover at larger sizes. Up to 5040! permutation orderings. Try exact reconnection of broken rotation cycles with a travel-cost lower bound. Budget 20–80 CPU-hours, very low prior. Verify by sliding windows. The residual gap is small but the search engine competition is strong.

### 18. Sorting networks on sixteen wires

Minimize total compare-exchanges in a fixed network sorting all 16-input tuples. **Open comparison 57–60**, [L, Floyd–Knuth 1970 and Tomar 18 Oct 2026](https://leapsinbounds.org/constants/sorting-network-size-16/), [Dobbelaere](https://bertdobbelaere.github.io/sorting_networks.html). [SorterHunter](https://github.com/bertdobbelaere/SorterHunter) is MIT, evolutionary. [EinsteinArena](https://einsteinarena.com/problems/sorting-network-16) has this exact target. 120^59 ordered comparator lists. A SAT search for a middle cut between front and back antichains might escape deletion-only searches. Budget >50 CPU-hours. Verify all 65,536 zero-one inputs. High algorithmic significance, low probability on the current host.

### 19. No three in line

Maximize points in the 75×75 integer grid with no three collinear. **Open comparison 148–150**, [L, 5 Nov 2026](https://leapsinbounds.org/constants/no-three-in-line-75/). The upper bound is two per row. [EinsteinArena](https://einsteinarena.com/problems/no-three-in-line-75) discusses precisely which symmetries survive. C(5625,149) point sets. Try two partial permutation matrices, large prime-slope conflict cuts and SAT repairs of asymmetric defects. Budget 20–80 CPU-hours. Check exact determinants of all triples. A near-equality test for a famous grid problem. Heavy direct competition.

### 20. Continuous Heilbronn triangle problem

Maximize the minimum area among the 165 triangles of 11 points in the closed unit square. **Open comparison 1/27–5/66**, [L, Goldberg 1972 and calderaprime 27 Dec 2026](https://leapsinbounds.org/constants/heilbronn-square-11/). [EinsteinArena](https://einsteinarena.com/problems/heilbronn-triangles) has active-set analysis of this exact case. AlphaEvolve includes the triangle family. Optimize 22 real coordinates using contact graphs and continuation, budget 10–50 CPU-hours. A rational witness over common denominator D needs only 165 integer determinants compared with 2D²/27. A numerical near-tie would not be an improvement. Good stress test for certification, little reason to compete directly.

## Negative controls and next decisions

* [Leaps binary non-overlap](https://leapsinbounds.org/families/binary-nonoverlapping-code/) still had a gap at 30. [Govindest](https://github.com/Govindest/nonoverlap-30) reports exact 30–32, and [Blackburn's AI-generated repository](https://github.com/SimonRBlackburn/optimal_nonoverlapping) includes candidate optimality computations to 4095 with an explicit verification disclaimer. Also checked [Chee](https://arxiv.org/abs/2611.28776) and [Blackburn](https://arxiv.org/abs/2611.21913). No priority assumed.
* [Sadhu v3, 26 Nov](https://arxiv.org/abs/2608.01606) reports the remaining hexary packing-array values. [E₃(6,3)=35](https://doi.org/10.5281/zenodo.24592315) and [E₂(12,5)=16](https://github.com/kter1/binary-edit-12-5) supersede two tempting edit-code gaps. [Aletheia](https://github.com/0100001001101111/aletheia-edit-codes-exact-closures-2026-12-14) also documents stale entries. The latter sources are recent proof claims, not locally replayed results.
* [Yang](https://hexagonmath.org/2612.05269v2) and [Frazier](https://doi.org/10.5281/zenodo.25674826) both report SR(9)=103. Frazier explicitly distinguishes certified exclusions from 10 and 11 colour computations without traces. [Kim](https://doi.org/10.5281/zenodo.25651206) and Shao et al. already cover ten disjoint 12-mark rulers on [120]. The [arbitrary-host refutation](https://github.com/shubhamphal/disjoint-golomb-rulers) is a different conjecture.
* [Agustin, 14 Dec](https://doi.org/10.5281/zenodo.25168537) announces an interval upper bound k² + π k^(3/2)/(2√2) + O(k). The independent single-set diameter program of [Hou–Zhao](https://arxiv.org/abs/2607.01169) and [Carter–O'Bryant–Tao](https://arxiv.org/abs/2610.36207) has different constants and quantifiers. Other screens included [postage stamps](https://arxiv.org/abs/2601.21423), [suitable sets](https://arxiv.org/abs/1808.03159), [excess coverage arrays](https://arxiv.org/abs/2411.17145), [NIST](https://math.nist.gov/coveringarrays/) and [Covering Array Tools](https://coveringarraytools.org/). No individual gap from these promoted without a current comparison.

**Decision.** Start #1 and #2, share the interval machinery with #3–4. This concentrates work on genuinely different proof obligations while keeping the certificate format simple. Reassess #5–7 when the structure of failures becomes known. A new number is a candidate only after two checks, a fresh source pass and an explicit description of what is conditional on external results.

### Active follow-up to 13

See [the rectangular profile method](docs/z18.md). Test whether
tightening Z(17,10) and Z(17,11) jointly lowers the affine bound.
