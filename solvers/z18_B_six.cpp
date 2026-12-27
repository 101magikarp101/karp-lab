// Free action of C6 or S3 on rows. Arbitrary column action.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <iostream>
#include <vector>
using namespace std;

int mul(int x, int y, bool dihedral) {
    // C3 times C2, with the involution acting by inversion in S3.
    int sign = dihedral && x >= 3 ? -1 : 1;
    return 3*((x/3)^(y/3)) + (3+x%3+sign*(y%3))%3;
}

struct Type {
    unsigned mask;
    // bits for counts at least 1, 2, 3
    unsigned long long layer[48][3] = {};
};

bool pair_ok(const Type &x, const Type &y) {
    for (int i = 0; i < 48; ++i) {
        auto a = x.layer[i], b = y.layer[i];
        if ((a[0]&b[2]) | (a[1]&b[1]) | (a[2]&b[0])) return false;
    }
    return true;
}

bool compatible(const Type &x, const Type &y, const Type &z) {
    // Pairs with x have already been checked.
    for (int i = 0; i < 48; ++i) {
        auto a = x.layer[i], b = y.layer[i], c = z.layer[i];
        auto two = b[1] | c[1];
        if ((b[0]&c[2]) | (b[1]&c[1]) | (b[2]&c[0]) |
            (b[0]&c[0]&(a[1] | (a[0]&two)))) return false;
    }
    return true;
}

void solve(bool dihedral, int r, int t, int p) {
    vector<int> blocks(r, 6);
    blocks.insert(blocks.end(), t, 3);
    blocks.insert(blocks.end(), p, 2);
    blocks.insert(blocks.end(), 18-6*r-3*t-2*p, 1);
    unsigned L[6][2][512] = {};
    for (int g = 0; g < 6; ++g) {
        int pos = 0;
        for (int size : blocks) {
            for (int i = 0; i < size; ++i) {
                int j = 0;
                if (size == 6) j = mul(g, i, dihedral);
                if (size == 3) j = mul(g, i, dihedral)%3;
                if (size == 2) j = i^(g/3);
                L[g][(pos+i)/9][1<<((pos+i)%9)] = 1u << (pos+j);
            }
            pos += size;
        }
        for (int h = 0; h < 2; ++h)
            for (int m = 1; m < 512; ++m)
                L[g][h][m] |= L[g][h][m&(m-1)] | L[g][h][m&-m];
    }
    auto translate = [&](unsigned m, int g) {
        return L[g][0][m&511] | L[g][1][m>>9];
    };
    auto first = [&](unsigned m) {
        for (int g = 1; g < 6; ++g) if (translate(m, g) < m) return false;
        return true;
    };
    auto normalized = [&](unsigned m) {
        unsigned prev = 0;
        int last = 0;
        for (int size : blocks) {
            unsigned v = m & ((1u<<size)-1);
            if (size == last && v < prev) return false;
            // Use right translations on regular orbits and rotations
            // on cyclic quotient orbits. S3 triples have no such freedom.
            if (size == 6 || size == 2 || (size == 3 && !dihedral)) {
                for (int g = 1; g < size; ++g) {
                    unsigned z = 0;
                    for (int i = 0; i < size; ++i) if ((v>>i)&1)
                        z |= 1u << (size == 6 ? mul(i,g,dihedral) : (i+g)%size);
                    if (z < v) return false;
                }
            }
            last = size;
            prev = v;
            m >>= size;
        }
        return true;
    };
    vector<unsigned> fours;
    for (unsigned m = 0; m < (1u<<18); ++m)
        if (popcount(m) == 4 && first(m)) fours.push_back(m);
    if (fours.size() > 3072) abort();
    vector<Type> rows[19], anchors[19];
    for (unsigned m = 0; m < (1u<<18); ++m) {
        int d = popcount(m);
        bool anchor = d >= 11 && normalized(m);
        if (!anchor && !first(m)) continue;
        Type t{m};
        unsigned orbit[6];
        for (int g = 0; g < 6; ++g) orbit[g] = translate(m, g);
        bool ok = true;
        for (size_t i = 0; i < fours.size(); ++i) {
            int count = 0;
            for (unsigned r : orbit) count += (r&fours[i]) == fours[i];
            if (count > 3) { ok = false; break; }
            for (int j = 0; j < count; ++j)
                t.layer[i/64][j] |= 1ull << (i%64);
        }
        if (!ok) continue;
        if (first(m)) rows[d].push_back(t);
        if (anchor) anchors[d].push_back(t);
    }
    cerr << "action " << dihedral << " " << r << " " << t << " " << p << endl;
    for (int a = 11; a <= 18; ++a) {
        if (anchors[a].empty()) continue;
        long long tests = 0;
        for (const auto &x : anchors[a]) {
            vector<const Type*> pool[19];
            for (int d = max(0,33-2*a); d <= a; ++d)
                for (const auto &y : rows[d]) if (pair_ok(x,y)) pool[d].push_back(&y);
            for (int b = a; b >= 33-a-b; --b) {
                int c = 33-a-b;
                if (c < 0) continue;
                for (auto y : pool[b]) for (auto z : pool[c]) {
                    ++tests;
                    if (!compatible(x,*y,*z)) continue;
                    for (auto m : {x.mask,y->mask,z->mask})
                        for (int g = 0; g < 6; ++g) cout << bitset<18>(translate(m,g)) << endl;
                    exit(0);
                }
            }
        }
        cerr << (dihedral ? "S3 " : "C6 ") << fours.size() << " " << a
             << " " << anchors[a].size() << " " << tests << endl;
    }
}
int main() {
    for (bool d : {false,true})
        for (int r = 3; r >= 0; --r)
            for (int t = 0; 6*r+3*t <= 18; ++t)
                for (int p = 0; 6*r+3*t+2*p <= 18; ++p)
                    solve(d,r,t,p);
}
