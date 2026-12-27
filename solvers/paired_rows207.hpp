// Full pairs at order 207 and incremental circular differences.
#pragma once
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {
constexpr int n = 207;
using Mask = std::bitset<n>;
using Row = std::array<int,13>;
struct Pair { Mask a, b; };
std::vector<Row> bases;
std::vector<int> units;
std::vector<Pair> special;
std::unordered_map<Mask, Pair> images;

Mask transform(const Mask& a, int u, int t = 0) {
    Mask m;
    for (auto i = a._Find_first(); i < n; i = a._Find_next(i))
        m[(u*i+t)%n] = true;
    return m;
}

Mask row(const Row& a, int u, int t) {
    Mask m;
    for (int x : a) m[(u*x+t)%n] = true;
    return m;
}

void classify(int u) {
    int period = n / std::gcd(u-1, n);
    std::unordered_map<Mask, std::vector<Mask>> index;
    for (const Row& a : bases)
        for (int t = 0; t < period; ++t) {
            Mask m = row(a, 1, t);
            index[m ^ transform(m,u)].push_back(m);
        }

    Mask delta[n];
    for (int x = 0; x < n; ++x) {
        delta[x].flip(x);
        delta[x].flip(u*x%n);
    }
    int ordinary = 0, extra = 0;
    for (const Row& a : bases) for (int v : units)
        for (int t = 0; t < n; ++t) {
            Mask d;
            for (int x : a) d ^= delta[(v*x+t)%n];
            auto it = index.find(d);
            if (it == index.end()) continue;
            Mask b = row(a,v,t);
            for (const Mask& m : it->second) {
                if ((m & b).any()) continue;
                if (d.count() == 26) {
                    ++ordinary;
                    continue;
                }
                if (u != 116 || d.count() != 2)
                    throw std::runtime_error("unclassified pair");
                ++extra;
                special.push_back({m,b});
            }
        }
    std::cerr << "u=" << u << " ordinary=" << ordinary << " extra=" << extra << std::endl;
}

inline bool add(Mask& b, Mask& diff, int x) {
    for (auto y = b._Find_first(); y < n; y = b._Find_next(y)) {
        int d = (x+n-y)%n;
        if (diff[d]) return false;
        diff.set(d);
        diff.set(n-d);
    }
    b.set(x);
    return true;
}

// For a short pair, a full set
// forces the missing mates. Any residual space is filled by whole
// orbits, now also permitting fixed sites.
inline void extend(int u, const Mask& a, Mask b, Mask diff, int start,
            std::unordered_set<Mask>& out) {
    if (b.count()==12) {
        out.insert(a|b);
        return;
    }
    for (int x=start; x<n; ++x) {
        int y=u*x%n;
        if (x>y || a[x] || a[y] || b[x] || b[y]) continue;
        if (x<y && b.count()==11) continue;
        Mask next=b, d=diff;
        if (add(next,d,x) && (x==y || add(next,d,y)))
            extend(u,a,next,d,x+1,out);
    }
}

inline std::unordered_set<Mask> short_pairs(int u, int period) {
    std::unordered_set<Mask> out;
    for (const auto& base : bases) for (int t=0; t<period; ++t) {
        Mask a = row(base,1,t);
        Mask forced = transform(a,u) & ~a;
        if (forced.count()>12) continue;
        Mask b,diff;
        for (auto x=forced._Find_first(); x<n; x=forced._Find_next(x))
            if (!add(b,diff,x)) throw std::runtime_error("bad required set");
        extend(u,a,b,diff,0,out);
    }
    return out;
}

} // namespace
