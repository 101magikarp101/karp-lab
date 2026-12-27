// Cross-check involution-paired partitions of Z/207. Generate each second
// class from scratch by sums. Normalize at the 13-set paired with the
// short class, independently of normalization in solvers/paired207.cpp.
#include "paired_rows207.hpp"

namespace {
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
