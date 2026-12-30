# Status & Reproduction Guide

Start with `git status -sb`, `make test`, and [RESULTS.md](RESULTS.md).
The directories `runs/`, `build/`, and `.cache/` are gitignored scratch space.
The user authorized pushes to `origin work` only.

## Current status · 30 December 2026

**Current priority — Lean certificates.** See [the subset proof](docs/z18.md#subset-caps).
The tightened caps apply to arbitrary selections, because completion
includes outside columns meeting the anchor. The resulting 36 > 26
slack contradiction supersedes the profile enumeration below. Verify
shared Metal negatives independently before claiming full independence.

- **$M(15) = 181$** — Complete & Lean-verified ([paper/cyclic/cyclic15.pdf](paper/cyclic/cyclic15.pdf)).
- **$M(16) = 209$** — Complete & Lean-verified ([paper/cyclic/cyclic16.pdf](paper/cyclic/cyclic16.pdf)).
- **$z(18,18;4,4) = 196$** — Computational result ([paper/z18/z18-eq196.pdf](paper/z18/z18-eq196.pdf), computational).

See [JOURNAL.md](JOURNAL.md) for the full chronological research log and [RESEARCH.md](RESEARCH.md) for other candidate problems if starting a new campaign.

## $z(18,18;4,4) = 196$ verification summary

Both **Solver A** (`solvers/z18_anchor_mt.cpp`, `solvers/z18_110_m7_pair6.cpp`, `solvers/z18_gpu_m7p5.mm`) and **independent Verifier B** (`verifiers/z18_anchor_B_mt.cpp`, `verifiers/z18_gpu_B.mm`) reported `P(10) ≤ 102` and `P(11) ≤ 109` at edge count `197`:

| Subcase | Solver A | Independent Verifier B | Result |
|---|---|---|---|
| `load 103`, max rows `8, 9, 10` | `experiments/z18/load103-at197.tsv` | `experiments/z18/load103-at197.tsv` | Excluded |
| `load 103`, max row `7` (`P(10) ≤ 102`) | `experiments/z18/load103-tail-mac.tsv` (`52,232/52,232` `empty`) | `experiments/z18/load103-verB-complete.txt` (`54,913,847` leaves, **`41,999/41,999` `complete10` `empty`**) | **Doubly excluded** |
| `load 110`, max rows `9, 10, 11` | `experiments/z18/load110-at197.tsv` | `experiments/z18/load110-at197.tsv` | Excluded |
| `load 110`, max row `8` (`minCol=8`) | `experiments/z18/load110-mc8-batch1.tsv`, `load110-mc8-batch2.tsv`, `load110-d6-complete.tsv` (sole survivor `4222` `empty`) | `experiments/z18/load110-max8-verB-complete.txt` (`407,611,446` leaves, sole survivor `4222` exact match, `empty`) | **Doubly excluded** |
| `load 110`, max row `7, pair ≥ 6` (`minCol=8`) | `experiments/z18/load110-m7-pair6.txt` (`272,609` leaves, `0` packed) | `experiments/z18/load110-m7-pair6-verB.txt` (`2,193,196` raw leaves, `0` packed) | **Doubly excluded** |
| `load 110`, max row `7, pair ≤ 5` (`minCol=8`) | `experiments/z18/load110-m7p5-d6-complete.tsv` (`1,730/1,730`, `1,573,635,266` leaves, `1,568,612,854` supports, `56/56` `empty`) | `experiments/z18/load110-m7p5-verB-complete.txt` & `.tsv` (`1,730/1,730`, **`1,573,635,266` leaves, `1,568,612,854` supports, `56/56` exact match, `empty`**) | **Doubly excluded (exact parity)** |

### Quick checks

```sh
# 1. Rebuild all LaTeX proof PDFs (incl. paper/z18-eq196.pdf)
make paper

# 2. Verify zero surviving degree-profile pairs at E=197 given P(10)<=102, P(11)<=109
python3 -c "
import sys; sys.path.insert(0, 'verifiers')
import z18_degree197 as z
z.CAP = (0, 17, 34, 51, 53, 61, 71, 81, 90, 96, 102, 109) + tuple(9*d+11 for d in range(12, 19))
z.COST = tuple(d*(d-14)+143-z.CAP[d] for d in range(19))
sys.argv = ['z18_degree197.py']; z.main()
"

# 3. Verify all M(15)=181 and M(16)=209 certificates
make test && make verify15 && make verify16
```

## Optional future follow-ups

- Pick the next target problem from [RESEARCH.md](RESEARCH.md).
- Update `docs/z18.md` if you want a longer narrative companion to `paper/z18-eq196.pdf`.
- External publication or pushing outside `origin work` requires explicit user permission per [AGENTS.md](AGENTS.md).
