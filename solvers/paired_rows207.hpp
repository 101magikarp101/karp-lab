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

} // namespace
