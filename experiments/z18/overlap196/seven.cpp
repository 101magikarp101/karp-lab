// Can 16 rows of size <=4 on seven points have degrees all nine?
// At least fifteen rows must have size four. They must be distinct.
// A triple of points lies in at most two rows and a pair in at most five.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>
using namespace std;
using u = unsigned;
vector<u> blocks;
int used[128] = {}, deg[7] = {}, families = 0, extensions = 0, balanced = 0,
    sixteen = 0;
bool insertable(u x) {
  for (u q = x; q; q = (q - 1) & x) {
    if (popcount(q) == 2 && used[q] >= 5)
      return false;
    if (popcount(q) == 3 && used[q] >= 2)
      return false;
  }
  return true;
}
void change(u x, int d) {
  for (u q = x; q; q = (q - 1) & x)
    used[q] += d;
  for (int i = 0; i < 7; i++)
    if (x >> i & 1)
      deg[i] += d;
}
void search(int d, int first) {
  if (d == 15) {
    families++;
    for (int i = first; i < 35; i++)
      if (insertable(blocks[i]))
        sixteen++;
    for (u x = 0; x < 128; x++)
      if (popcount(x) == 3 && insertable(x)) {
        extensions++;
        change(x, 1);
        if (all_of(begin(deg), end(deg), [](int a) { return a == 9; }))
          balanced++;
        change(x, -1);
      }
    return;
  }
  for (int i = first; 35 - i >= 15 - d; i++)
    if (insertable(blocks[i])) {
      change(blocks[i], 1);
      search(d + 1, i + 1);
      change(blocks[i], -1);
    }
}
int main() {
  for (u x = 0; x < 128; x++)
    if (popcount(x) == 4)
      blocks.push_back(x);
  search(0, 0);
  cout << families << ' ' << extensions << ' ' << balanced << ' ' << sixteen
       << '\n';
}
