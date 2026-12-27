// Enumerate full invariant pair unions by completing a forced partner
// using unordered sums. Shared by both involution checks.
#pragma once
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_set>
#include <vector>

namespace {
constexpr int n = 207;
using Row = std::array<int,13>;
using Set = std::bitset<n>;
using List = std::vector<Set>;
using Family = std::unordered_set<Set>;
std::vector<Row> library;
int u;
Set fixed;
List orbits;
Family special;
Family tails;

void init(int v) {
    u = v;
    fixed.reset();
    orbits.clear();
    for (int i = 0; i < n; ++i) {
        int j = i*u%n;
        if (i == j) fixed.set(i);
        if (i <= j) {
            Set s;
            s.set(i).set(j);
            orbits.push_back(s);
        }
    }
}

struct Candidate {
    Set marks, sums;
    bool insert(int x) {
        marks.set(x);
        for (auto y = marks._Find_first(); y < n; y = marks._Find_next(y)) {
            int z = (x+y)%n;
            if (sums[z]) return false;
            sums.set(z);
        }
        return true;
    }
    bool insert(Set m) {
        for (auto x = m._Find_first(); x < n; x = m._Find_next(x))
            if (!insert(int(x))) return false;
        return true;
    }
};

void pad(const Set& used, const Candidate& b, int left, int start, List& results) {
    if (!left) {
        results.push_back(b.marks);
        return;
    }
    for (int i = start; i < int(orbits.size()); ++i) {
        const Set& s = orbits[i];
        if ((used & s).any() || int(s.count()) > left) continue;
        Candidate next = b;
        if (next.insert(s)) pad(used,next,left-int(s.count()),i+1,results);
    }
}

Set translate(const Row& a, int h) {
    Set m;
    for (int x : a) m.set((x+h)%n);
    return m;
}

Set missing(const Set& a) {
    Set s;
    for (const auto& p : orbits)
        if ((p & a).any()) s |= p;
    return s & ~a;
}

void full_pairs() {
    int normal = 0, exceptional = 0;
    for (auto& r : library) for (int t = 0; t < n / int(fixed.count()); ++t) {
        Set a = translate(r,t);
        Set m = missing(a);
        if (m.count() == 13) {
            ++normal;
            continue;
        }
        Candidate b;
        if (!b.insert(m)) throw std::logic_error("non-Sidon image");
        List partners;
        pad(a|m,b,13-int(m.count()),0,partners);
        for (auto& p : partners) {
            ++exceptional;
            if (u != 116 || ((p|a)&fixed).count() != 8)
                throw std::runtime_error("unexpected full pair");
            for (int v = 1; v < n; ++v) if (std::gcd(v,n)==1)
                for (int h = 0; h < n; h += 9) {
                    Set s;
                    for (int i = 0; i < n; ++i)
                        if (a[i] || p[i]) s.set((i*v+h)%n);
                    special.insert(s);
                }
        }
    }
    std::cerr << "u=" << u << " normal=" << normal << " exceptional=" << exceptional << std::endl;
}

} // namespace
