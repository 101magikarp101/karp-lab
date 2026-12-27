// Cross-check involution-paired partitions of Z/207. Generate each second
// class from scratch by sums. Normalize at the 13-set paired with the
// short class, independently of normalization in solvers/paired207.cpp.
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
    std::cout << "u=" << u << " normal=" << normal << " exceptional=" << exceptional << std::endl;
}

// Normalize the full class A paired with the 12-set B. With two
// exceptional unions already chosen, all residual fixed sites and
// mates of singletons from A are forced in B.
void prefixes() {
    int total = 0;
    for (auto& r : library) for (int t = 0; t < 9; ++t) {
        Set a = translate(r,t);
        Set m = missing(a);
        if ((a & fixed).count() < 2 || (a|m|fixed).count() > 41) continue;
        List options;
        for (const auto& s : special)
            if ((s & a).none()) options.push_back(s);
        Candidate start;
        if (!start.insert(m)) throw std::logic_error("bad singleton");
        for (int i = 1; i < int(options.size()); ++i)
            for (int j = 0; j < i; ++j) {
                if ((options[i] & options[j]).any()) continue;
                Set used = a | m | options[i] | options[j];
                Candidate b = start;
                if (!b.insert(fixed & ~used)) continue;
                List ends;
                pad(used|fixed,b,12-int(b.marks.count()),0,ends);
                for (const Set& end : ends) {
                    ++total;
                    tails.insert(~(used|end));
                }
            }
    }
    std::cout << "images=" << special.size() << " prefixes=" << total
              << " tails=" << tails.size() << std::endl;
}
// Search on the 130 original sites. Materialize every ordinary union
// once. Pick a row covering the least free site, recur in its filtered
// list, and look up the entire remaining 26-set for the fifth row.
List ordinary, live[6];
Family last;
bool search(const Set& free, int left) {
    if (left == 1) return last.contains(free);
    auto p = free._Find_first();
    for (const auto& s : live[left]) {
        if (!s[p]) continue;
        if (left > 2) {
            auto& next = live[left-1];
            next.clear();
            for (const auto& r : live[left])
                if ((r&s).none()) next.push_back(r);
            if (int(next.size()) < left-1) continue;
        }
        if (search(free^s,left-1)) return true;
    }
    return false;
}

void finish() {
    for (const auto& r : library)
        for (int i = 1; i < n; ++i) if (std::gcd(i,n) == 1 && i < u*i%n)
            for (int t = 0; t < n; ++t) {
                Set both;
                for (int x : r) {
                    int y = (i*x+t)%n;
                    both.set(y).set(u*y%n);
                }
                if (both.count() == 26) ordinary.push_back(both);
            }
    long long scanned = 0;
    for (const auto& free : tails) {
        if (free.count() != 130 || (free&fixed).any() || missing(free).any())
            throw std::logic_error("bad remainder");
        live[5].clear();
        last.clear();
        for (const auto& s : ordinary)
            if ((s&free) == s) {
                live[5].push_back(s);
                last.insert(s);
            }
        scanned += live[5].size();
        if (search(free,5)) throw std::runtime_error("cover exists");
    }
    std::cout << "ordinary=" << ordinary.size() << " scanned=" << scanned
              << " all tails empty\n";
}
}

int main() {
    Row r;
    while (std::cin >> r[0]) {
        for (int i = 1; i < 13; ++i)
            if (!(std::cin >> r[i])) throw std::runtime_error("short base");
        Candidate c;
        for (int x : r) if (x < 0 || x >= n || !c.insert(x))
            throw std::runtime_error("bad base");
        library.push_back(r);
    }
    if (library.size() != 493) throw std::runtime_error("expected full library");
    for (int v : {91,206,116}) {
        init(v);
        full_pairs();
    }
    prefixes();
    finish();
}
