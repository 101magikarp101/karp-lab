#include <algorithm>
#include <bit>
#include <iostream>
#include <vector>
// Input per line: anchor degree k, target E, seventeen k-bit row masks.
// Output: threshold, supports, labels, pairs, endpoints expanded, color
// survivors, fallback visits, possible (0 proves rejection of this core).
using namespace std;
using u = unsigned;
using V = vector<u>;
int pc(u x) { return popcount(x); }
V A, B, Z, Y;
bool legal(u x, const V &V) {
  for (u y : V)
    if (pc(x & y) >= 4)
      return false;
  return true;
}
bool adj(u x, u y) { return legal(x & y, B); }
// First-fit coloring in decreasing weight. Stop when the bound suffices
// or when we already have as many color maxima as available slots.
int bound(const V &C, int n, int need) {
  vector<V> colors;
  int wt = 0;
  for (u x : C) {
    int j = 0;
    for (auto &group : colors) {
      if (none_of(group.begin(), group.end(), [&](u y) { return adj(x, y); }))
        break;
      j++;
    }
    if (j == (int)colors.size()) {
      wt += pc(x) - 10;
      if (wt >= need || j + 1 >= n)
        return wt;
      colors.emplace_back();
    }
    colors[j].push_back(x);
  }
  return wt;
}
// Exact weighted clique fallback. Input stays sorted by nonincreasing weight.
long long visits;
bool extend(const V &C, int slots, int need) {
  ++visits;
  if (need <= 0)
    return true;
  if (slots == 0 || bound(C, slots, need) < need)
    return false;
  for (size_t i = 0; i < C.size(); i++) {
    int weight = pc(C[i]) - 10;
    if (weight * slots < need)
      break;
    if (weight >= need)
      return true;
    V next;
    for (size_t j = i + 1; j < C.size(); j++)
      if (adj(C[i], C[j]))
        next.push_back(C[j]);
    if (extend(next, slots - 1, need - weight))
      return true;
  }
  return false;
}

int main() {
  V C[18];
  for (u x = 0; x < 1 << 17; x++)
    C[pc(x)].push_back(x);
  int k, E;
  while (cin >> k >> E) {
    A.assign(k, 0);
    B.clear();
    Z.clear();
    Y.clear();
    int w = 0;
    for (int i = 0; i < 17; i++) {
      u x;
      cin >> x;
      w += pc(x);
      for (int j = 0; j < k; j++)
        if (x >> j & 1)
          A[j] |= 1 << i;
    }
    for (int a = 0; a < k; a++)
      for (int b = 0; b < a; b++) {
        u p = A[a] & A[b];
        if (pc(p) >= 4)
          B.push_back(p);
        for (int c = 0; c < b; c++) {
          u z = p & A[c];
          if (pc(z) >= 4)
            Z.push_back(z);
        }
      }
    bool safe = true;
    for (int d = 17; d >= 11; --d)
      for (auto x : C[d])
        if (legal(x, Z)) {
          Y.push_back(x);
          safe &= !adj(x, x);
        }
    int m = 18 - k, W = E - k - w, ex = W - 10 * m, H = 7;
    for (int n = 2; n <= m; n++) {
      int S = 10 * n + max(n, ex), L = 0;
      for (int i = 0; i < S; i++)
        L += i / 17;
      H = min(H, 1 + (L - 1) / (n * (n - 1) / 2));
    }
    // All heavy supports must be distinct, or fall back to inconclusive.
    bool possible =
        !safe || ex <= 0 || (!Y.empty() && pc(Y.front()) >= 10 + ex);
    int edges = 0, branches = 0, labels = 0, endpoints = 0;
    visits = 0;
    // Index only the pairs that could witness the forced overlap.
    vector<V> nbr(Y.size());
    vector<bool> built(Y.size());
    if (!possible)
      for (u J : C[H]) {
        if (!legal(J, B))
          continue;
        ++labels;
        V bucket;
        for (u i = 0; i < Y.size(); i++)
          if ((J & Y[i]) == J)
            bucket.push_back(i);
        for (u i : bucket) {
          u x = Y[i];
          for (u j : bucket) {
            if (j >= i)
              break;
            u y = Y[j], z = x & y;
            if (!legal(z, B))
              continue;
            // Count this pair only on the H largest bits of its intersection.
            while (pc(z) > H)
              z &= z - 1;
            if (z != J)
              continue;
            ++edges;
            if (!built[i]) {
              for (u v : Y)
                if (adj(x, v))
                  nbr[i].push_back(v);
              built[i] = true;
              ++endpoints;
            }
            int rem = ex - (pc(x) + pc(y) - 20);
            V T;
            for (u v : nbr[i])
              if (adj(y, v))
                T.push_back(v);
            if (rem <= 0 || bound(T, m - 2, rem) >= rem) {
              ++branches;
              if (extend(T, m - 2, rem))
                possible = true;
            }
          }
        }
        if (possible)
          break;
      }
    cout << H << ' ' << Y.size() << ' ' << labels << ' ' << edges << ' '
         << endpoints << ' ' << branches << ' ' << visits << ' ' << possible
         << '\n';
  }
}
