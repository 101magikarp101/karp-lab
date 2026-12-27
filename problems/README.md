# Sidon partitions and packings

A line has five whitespace-separated fields, conventionally separated by tabs. Use decimal numbers with no leading zeros and a single ASCII colour word.

    family  n  k  j  word

The word has exactly n characters. The available k labels are the first k of 0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ. Each position belongs to the indicated class. Positions start at 0 for cyclic groups, and at 1 for intervals. In the code a global shift by one for linear problems preserves all sum equalities.

* **cyclic** uses the entire group of residues modulo n. Every class has distinct unordered two-term sums modulo n, including doubles. Set j=0. Empty classes allowed. The modular Sidon–Ramsey number M(k) is the **least failing modulus**. Certifying M(k)>t requires existence at every modulus 1 through t.
* **interval** uses all integers 1 through n. Same rule over the integers and j=0. Empty classes allowed. SR(k) is the least failing length. One assignment at n shows SR(k)≥n+1 by restriction.
* **rulers** uses integers 1 through n. There are k disjoint classes of exactly j>0 elements each. A dot indicates an unused position. Each class has distinct positive distances, and different classes can reuse a distance. H(k,j) is the minimum such n. Any accepted line proves an upper bound. If n=kj, counting proves optimality.

For equivalence take distinct ordered pairs (a,b) and (c,d) of unequal elements with a−b=c−d. Then a+d=c+b and the unordered pairs differ, since otherwise a=b or the original ordered pairs coincide. Conversely a nontrivial sum equality a+d=c+b cannot share a summand by cancellation. It gives distinct representations of a nonzero difference. In the cyclic case this tests both orientations, including the forbidden order-two difference.

## Published benchmarks

All numerical data below were re-encoded into this project's format. The two validators check each line from scratch. No third-party solver is needed.

* [yang.tsv](benchmarks/yang.tsv) adapts Appendix A of Yang-Guang Yang, [Exact certificates for modular Sidon-Ramsey numbers, cyclic lifts and anti-Ramsey partitions](https://hexagonmath.org/2612.07030v1), 24 Dec 2026, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The values were transcribed from the PDF, joining the two fragments on rows 100–154, adding the problem parameters and retaining the colour labels. The TSV inherits CC BY 4.0. Source PDF SHA-256 479c2b5930b187bc61002d91c7a40e165c6a5c330a470c989c3da99c97344f74.
* [rrg.tsv](benchmarks/rrg.tsv) encodes the interval partitions from [Roldán, Raggi and Garibay](https://github.com/mraggi/sidon-ramsey-verification/blob/main/lower_partitions.json), [paper](https://arxiv.org/abs/2611.41715v2). Class lists mapped in order to labels. [MIT notice](benchmarks/RRG-LICENSE.txt). Source JSON SHA-256 e436520b03434cc277192a19fe394565e1381090e1da5aaaa9695d698f33f8e3.
* [xfl.tsv](benchmarks/xfl.tsv) encodes numerical examples from Xiu, Fan and Liang, [On Disjoint Golomb Rulers](https://arxiv.org/abs/1405.4535), Table IV. Only numerical point assignments, no text or software. For H(9,13), Table II says 135 but the Table IV example contains 136. We record what the printed points prove, and retain 135 as the external comparison until resolved. Source PDF SHA-256 11b4bcd0bf4f89ca21c927f7e3d8396638daf1c0de2c0c7a37298bc77cf9b86d.

Use 'make benchmark' from the root. See RESULTS.md for any later improvements. A benchmark is a control, not necessarily the latest known value.
