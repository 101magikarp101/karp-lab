// Complete the C5 quotients printed by z18_B_prime.py.
#include <algorithm>
#include <bit>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

unsigned a[18];
int need;
vector<unsigned> choices[9];
long long nodes[10];

// Check all quadruples whose largest row index lies in [lo, hi).
bool valid(int lo, int hi) {
    for (int i = lo; i < hi; ++i) for (int j = 0; j < i; ++j) {
        unsigned b = a[i] & a[j];
        if (popcount(b) < 4) continue;
        for (int l = 0; l < j; ++l) {
            unsigned c = b & a[l];
            if (popcount(c) < 4) continue;
            for (int m = 0; m < l; ++m)
                if (popcount(c & a[m]) >= 4) return false;
        }
    }
    return true;
}

unsigned rotate5(unsigned v) {
    return ((v << 1) & 31) | (v >> 4);
}

void search(int t) {
    nodes[t]++;
    if (t == 9) {
        for (unsigned f = 0; f < 512; ++f) {
            if (popcount(f) < need) continue;
            for (int i = 0; i < 3; ++i)
                a[i] = (a[i] & ~7u) | ((f >> (3*i)) & 7);
            if (valid(0, 18)) {
                for (unsigned r : a) cout << bitset<18>(r) << endl;
                exit(0);
            }
        }
        for (int i = 0; i < 3; ++i) a[i] &= ~7u;
        return;
    }
    int r = 3 + 5*(t/3), s = 3 + 5*(t%3);
    for (unsigned v : choices[t]) {
        for (int i = r; i < r+5; ++i) {
            a[i] |= v << s;
            v = rotate5(v);
        }
        if (valid(r, r+5)) search(t+1);
        for (int i = r; i < r+5; ++i) a[i] &= ~(31u << s);
    }
}

int main(int argc, char **argv) {
    bool raw = argc == 2 && string(argv[1]) == "--raw";
    int n = 0, k[9], x[3], y[3];
    while (cin >> k[0]) {
        for (int i = 1; i < 9; ++i) cin >> k[i];
        for (int &v : x) cin >> v;
        for (int &v : y) cin >> v;
        if (!(cin >> need)) return 2;
        fill(a, a+18, 0);
        for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) {
            if ((x[i] >> j) & 1)
                for (int r = 3+5*j; r < 8+5*j; ++r) a[r] |= 1u << i;
            if ((y[i] >> j) & 1) a[i] |= 31u << (3+5*j);
        }

        // The six cycle origins can be chosen to minimize the mask
        // on every edge of a spanning forest of nonconstant blocks.
        int component[] = {0, 1, 2, 3, 4, 5};
        for (int t = 0; t < 9; ++t) {
            int u = component[t/3], w = component[3+t%3];
            choices[t].clear();
            for (unsigned v = 0; v < 32; ++v) {
                if (popcount(v) != k[t]) continue;
                unsigned least = v;
                if (!raw && u != w)
                    for (unsigned z = rotate5(v); z != v; z = rotate5(z))
                        least = min(least, z);
                if (v == least) choices[t].push_back(v);
            }
            if (k[t] && k[t] < 5)
                for (int &h : component) if (h == u) h = w;
        }
        if (valid(0, 18)) search(0);
        ++n;
    }
    cerr << n << " quotients, nodes";
    for (auto v : nodes) cerr << " " << v;
    cerr << endl;
    return n == 3436 && cin.eof() ? 0 : 2;
}
