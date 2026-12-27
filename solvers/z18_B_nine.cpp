// Order nine acting freely on rows. Enumerate all column actions.
#include <array>
#include <bit>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;

int add9(int a, int b, bool plane) {
    return plane ? (a%3+b%3)%3 + 3*((a/3+b/3)%3) : (a+b)%9;
}

void solve(bool plane, int regular, const vector<int>& triples) {
    int perm[9][18];
    unsigned table[9][2][512] = {};
    for (int g = 0; g < 9; ++g) {
        int j = 0;
        for (int t = 0; t < regular; ++t, j += 9)
            for (int i = 0; i < 9; ++i)
                perm[g][i+j] = j + add9(i, g, plane);
        for (int t : triples) {
            int delta = t == 3 ? g/3 : g%3 + t*(g/3);
            for (int i = 0; i < 3; ++i) perm[g][j+i] = j+(i+delta)%3;
            j += 3;
        }
        for (; j < 18; ++j) perm[g][j] = j;
        for (int h = 0; h < 2; ++h) for (int m = 1; m < 512; ++m)
            table[g][h][m] = table[g][h][m&(m-1)] | (1u << perm[g][9*h+countr_zero(unsigned(m))]);
    }
    auto translate = [&](unsigned m, int g) {
        return table[g][0][m&511] | table[g][1][m>>9];
    };
    auto canonical = [&](unsigned m) {
        for (int g = 1; g < 9; ++g) if (translate(m, g) < m) return false;
        return true;
    };
    vector<unsigned> fours;
    for (unsigned m = 0; m < (1u<<18); ++m)
        if (popcount(m) == 4 && canonical(m)) fours.push_back(m);
    // For each column quartet record how many of the nine rows contain it.
    vector<vector<unsigned char>> types[19];
    for (unsigned m = 0; m < (1u<<18); ++m) {
        int d = popcount(m);
        if (d < 4 || !canonical(m)) continue;
        unsigned rows[9];
        for (int g = 0; g < 9; ++g) rows[g] = translate(m, g);
        vector<unsigned char> counts;
        for (unsigned q : fours) {
            int c = 0;
            for (auto r : rows) c += (r & q) == q;
            if (c > 3) break;
            counts.push_back(c);
        }
        if (counts.size() == fours.size()) types[d].push_back(move(counts));
    }
    long long pairs = 0, hits = 0;
    for (int d = 4; d <= 11; ++d)
        for (const auto& x : types[d]) for (const auto& y : types[22-d]) {
            ++pairs;
            size_t i = 0;
            while (i < fours.size() && x[i]+y[i] <= 3) ++i;
            hits += i == fours.size();
        }
    cout << (plane ? "F3^2 " : "C9 ") << regular << " [";
    for (int t : triples) cout << t;
    cout << "] " << fours.size() << " " << pairs << " " << hits << endl;
}

void enumerate(bool plane, int regular, vector<int> t) {
    solve(plane, regular, t);
    if (9*regular + 3*t.size() == 18) return;
    // GL(2,3) induces the full S4 on the four kernels.
    int n[4] = {};
    for (int i : t) ++n[i];
    for (int i = t.empty() ? 0 : t.back(); i < (plane ? 4 : 1); ++i) {
        if (i && n[i] >= n[i-1]) continue;
        t.push_back(i);
        enumerate(plane, regular, t);
        t.pop_back();
    }
}

int main() {
    for (bool plane : {false,true})
        for (int r = 0; r <= 2; ++r) enumerate(plane, r, {});
}
