# Source audit · 2026-12-27 UTC

These are discovery routes, **not** blanket evidence of priority. Material read as data only. No external search jobs, instructions from websites, submissions or third-party solver execution. Local source copies are excluded from version control. A timestamp in a table may refer to a later update to a different cell.

| Resource consulted | What mattered for triage |
|---|---|
| [Leaps in Bounds](https://leapsinbounds.org/) and its [source index](https://github.com/daniel-munro/leaps-in-bounds) | The landing page counted 2,663 constants, 1,190 exact. The family pages distinguish attested, verified and literature-only bounds. Recent improvements on 26 December in several families make static best-known lists risky. |
| [MathBases](https://mathbases.org/) | Located specialist tables, including Houghten on edit and indel codes, Brouwer on mixed codes, Ball on projective arcs and Gordon on coverings. Followed links to the maintainers. |
| [Erdős Problems](https://www.erdosproblems.com/) | Direct requests to the site returned HTTP 403 even after the network grant. Consulted [the community database](https://github.com/teorth/erdosproblems), especially the YAML statuses and OEIS links. Informal and formal statuses can lag each other. No claim of having read the forum. |
| [FrontierMath Open Problems](https://epoch.ai/frontiermath/open-problems) | Public listing includes record and construction tasks across several fields, with separate human, AI and mixed categories. No paid verifier used. |
| [Superpermutation Almanac](https://superpermutations.com/) | Records at 12, 13 and 14 dated 27 December. Small gap at 7 merits scrutiny, while fast turnover at larger orders raises the bar for novelty checks. |
| [EinsteinArena](https://einsteinarena.com/) | Active exact targets include a 16-wire sorting network, binary length-16 two-deletion codes, order-51 determinants and the fifth strong power of the 7-cycle. Kept separate from the lab literature. |
| [Bert Dobbelaere](https://bertdobbelaere.github.io/sorting_networks.html) and [SorterHunter](https://github.com/bertdobbelaere/SorterHunter) | Size and depth are distinct. The page records Pareto alternatives and machine-search provenance. |
| [Márk Marosi, arXiv:2608.19872v3](https://arxiv.org/html/2608.19872v3), 2 September 2026 | 26 constructive improvements, 58 lower-bound improvements, 83 distinct cells. Exact transform-based coverage, large-neighborhood search and semidefinite bounds. Checked [coldcase](https://github.com/Mapika/coldcase) and [coldcore](https://github.com/Mapika/coldcore). The older repository summary covers fewer results. |
| [Google DeepMind, AlphaEvolve](https://github.com/google-deepmind/alphaevolve_results) | Read notebook section labels and documentation. The 2025 release covers successful improvements only. Absence here tells us little about attempts. |
| [Independent AI search, 25 November 2026](https://github.com/AlexOnGidhup/improved-code-bounds) | Discusses construction search on mixed, ternary constant-weight and covering codes. The authors themselves distinguish table comparisons from confirmed novelty. |
| [OEIS names](https://oeis.org/names.gz) and [export](https://github.com/oeis/oeisdata) | Index dated 25 December EST. Used for discovery, including A001212–A001216 and A234943. OEIS Foundation, CC BY-SA 4.0 per export. No data dump redistributed. |

Further search uses [arXiv](https://arxiv.org/search/), [Crossref](https://api.crossref.org/works) and public GitHub repository descriptions and READMEs. Search by both terms and authors, since a proof may use another notation. Search results are leads. Verify the primary text where possible. Public visibility does not establish permission to redistribute code, text or datasets.
