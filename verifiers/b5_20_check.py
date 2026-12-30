"""Independent verifier for (B_5, B_20)-free graphs on N vertices.

A simple undirected graph G on N vertices is (B_5, B_20)-free iff:
  - Every red edge (u, v) in E(G) has at most 4 common red neighbours.
  - Every blue edge (u, v) not in E(G) (u != v) has at most 19 common blue neighbours.
"""
import sys


def verify_matrix(rows, max_red_cn=4, max_blue_cn=19):
    n = len(rows)
    assert n > 0, "Empty matrix"
    for i, r in enumerate(rows):
        assert len(r) == n, f"Row {i} has length {len(r)} != {n}"
        assert r[i] == 0, f"Diagonal entry ({i},{i}) != 0"
    for i in range(n):
        for j in range(i + 1, n):
            assert rows[i][j] == rows[j][i], f"Asymmetric at ({i},{j})"

    adj = [0] * n
    all_mask = (1 << n) - 1
    for i in range(n):
        m = 0
        for j in range(n):
            if rows[i][j]:
                m |= 1 << j
        adj[i] = m

    max_r = max_b = 0
    bad_r = bad_b = 0
    degs = [adj[i].bit_count() for i in range(n)]
    for i in range(n):
        ci = all_mask ^ adj[i] ^ (1 << i)
        for j in range(i + 1, n):
            if (adj[i] >> j) & 1:
                cn = (adj[i] & adj[j]).bit_count()
                if cn > max_r:
                    max_r = cn
                if cn > max_red_cn:
                    bad_r += 1
            else:
                cj = all_mask ^ adj[j] ^ (1 << j)
                bcn = (ci & cj).bit_count()
                if bcn > max_b:
                    max_b = bcn
                if bcn > max_blue_cn:
                    bad_b += 1

    ok = (bad_r == 0 and bad_b == 0)
    print(f"N={n} deg=[{min(degs)},{max(degs)}] edges={sum(degs)//2} "
          f"maxRedCN={max_r} (bad={bad_r}) maxBlueCN={max_b} (bad={bad_b}) "
          f"RESULT={'PASS' if ok else 'FAIL'}")
    return ok


if __name__ == "__main__":
    path = sys.argv[1]
    rows = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            rows.append([int(c) for c in s if c in "01"])
    sys.exit(0 if verify_matrix(rows) else 1)
