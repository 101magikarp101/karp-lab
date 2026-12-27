// Project affine 13-sets disjoint from their negatives onto the
// nonzero pairs of Z/207, retaining a representative to colour each.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int n = 207;
using Mask = __uint128_t;
using Small = std::uint64_t;
using Row = std::array<int, 13>;
struct Lift { int base, scale, offset; };

std::vector<Row> bases;
std::vector<Mask> masks;
std::vector<Lift> lifts;
std::string word;
constexpr char colours[] = "0123456789ABCDEF";

Mask site(int x) {
    return Mask(1) << std::min(x, n - x);
}

void read() {
    for (std::string line; std::getline(std::cin, line);) {
        std::istringstream in(line);
        Row row;
        for (int& x : row)
            if (!(in >> x) || x < 0 || x >= n) throw std::runtime_error("bad library row");
        std::string extra;
        if (in >> extra) throw std::runtime_error("extra field");
        bool seen[n]{};
        for (int a : row) for (int b : row) {
            if (a == b) continue;
            int d = (a + n - b) % n;
            if (seen[d]) throw std::runtime_error("repeated directed difference");
            seen[d] = true;
        }
        if (!std::is_sorted(row.begin(), row.end()) ||
            std::adjacent_find(row.begin(), row.end()) != row.end())
            throw std::runtime_error("expected increasing marks");
        bases.push_back(row);
    }
    // Negation leaves projected supports unchanged.
    for (int u = 1; u <= n / 2; ++u) {
        if (std::gcd(u, n) != 1) continue;
        for (int i = 0; i < int(bases.size()); ++i) {
            for (int h = 0; h < n; ++h) {
                Mask mask = 0;
                for (int a : bases[i]) {
                    int x = (u * a + h) % n;
                    if (!x || (mask & site(x))) {
                        mask = 0;
                        break;
                    }
                    mask |= site(x);
                }
                if (mask) {
                    masks.push_back(mask);
                    lifts.push_back({i, u, h});
                }
            }
        }
    }
    if (masks.empty()) throw std::runtime_error("no eligible rows");
}

Mask put(Lift p, int i) {
    Mask used = 0;
    for (int a : bases[p.base]) {
        int x = (p.scale * a + p.offset) % n;
        if (word[x] != '.' || (x && word[n - x] != '.'))
            throw std::runtime_error("overlap in lifted solution");
        word[x] = colours[2 * i];
        if (x) word[n - x] = colours[2 * i + 1];
        used |= site(x);
    }
    return used;
}

} // namespace
