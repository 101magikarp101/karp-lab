# Kernel sizing for z(18;4) ≤ 196 and ≤ 198

Experiments behind the plan in [NEXT_STEPS.md](../../../NEXT_STEPS.md). Results
and failures are in [JOURNAL.md](../../../JOURNAL.md). Counts are sampling
estimates and the linear programs use floating point. None of this is a proof.

Notation: a core k@w is a 17×k matrix of weight w with no 3×4 block. A core is
stored as 17 row masks. Build C++ with `clang++ -O3 -mcpu=native -std=c++20`.
Scripts expect the binaries and data in the current directory, so work in a
scratch copy. First run `gunzip -k samples/sev8.txt.gz`.

| Files | Purpose |
|---|---|
| `hit.cpp` | Unweighted certificates for cores. Used by the Lean check in `lean/leaps/outside` |
| `config_lp.py`, `lp_dual.py`, `nodes.py` | Linear program for the outside columns, sparse and integer certificates |
| `slp.py`, `slr.py`, `jlp.py`, `canon.py` | Variants that failed: partial cores, row caps, fewer columns, fixed formulas |
| `lam.py`, `share.cpp`, `robust.py` | One certificate for many cores (failed) |
| `sev.cpp`, `samples/sev8.txt.gz` | The 8,176 classes of eight 7-sets on 11 points |
| `tcount.cpp`, `tb.cpp`, `t111.cpp` | Partial sets per class: for 196, with score pruning, and for 198 |
| `est.cpp`, `cnt.cpp`, `colk.cpp`, `bb.cpp` | Class count and search size estimates |
| `split.cpp`, `split_rows.cpp` | Sampling cores by score. The second also saves the rows (`.m` files) |
| `fit_loop.py`, `loopr.py`, `scores.txt`, `scores_convex.txt`, `identity.py` | Zero-sum scores: fits, fitted values, exact check of the identity |
| `prof.py`, `wfit.py`, `ofit.py`, `oval.cpp` | Score variants that gave little: degree profiles, cost weights, outside columns. They need the `.bin` samples from the fits |
| `pk.cpp`, `yan.cpp`, `lns.cpp`, `uni.cpp`, `wit.py` | Outside columns and heavy cores |
| `throughput.lean`, `mask_loop.lean` | Kernel timing |
| `samples/` | Sampled cores (`ty_*` typical, `i*` for `hit.cpp`, `score_*` score survivors), certificates (`*.cert`), the 196 matrix by columns (`w196.txt`) |
