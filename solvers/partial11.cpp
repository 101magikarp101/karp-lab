// Given the full affine library at 207, test partial order-11 developments.
// Require 15 full rows in all. This relaxation ignores the last 12 sites.
#include "clique8.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <ctime>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using Sites = std::bitset<207>;
using Row = std::array<int, 13>;
using List = std::vector<Sites>;
std::vector<Row> bases;
std::array<Sites, 11> orbit;
std::array<List, 10> pool;

// Enumerate disjoint extensions in increasing row order.
int extend(int left) {
    int best = 0;
    auto& rows = pool[left];
    for (int i = 0; i < int(rows.size()); ++i) {
        if (int(rows.size()) - i <= best) break;
        if (left == 1) return 1;
        auto& next = pool[left-1];
        next.clear();
        for (int j = i+1; j < int(rows.size()); ++j)
            if ((rows[i] & rows[j]).none()) next.push_back(rows[j]);
        if (int(next.size()) >= best)
            best = std::max(best, 1 + extend(left-1));
        if (best == left) break;
    }
    return best;
}

bool anchor(const Row& a, int t) {
    Sites all;
    for (int x : a) {
        int y = (x+t)%207;
        for (int i = 0; i < 11; ++i) {
            if (all[y]) return false;
            all.set(y);
            y = 55*y%207;
        }
    }
    for (auto& s : orbit) s.reset();
    for (int x : a) {
        int y = (x+t)%207;
        for (auto& s : orbit) {
            s.set(y);
            y = 55*y%207;
        }
    }
    return true;
}

// Index the image rows by the particular developed classes they meet.
std::array<List, 2048> bins;
void index_rows(int missing) {
    for (auto& b : bins) b.clear();
    int label[207]{};
    for (int i = 0; i < 11; ++i)
        for (int x = 0; x < 207; ++x)
            if (orbit[i][x]) label[x] = 1 << i;
    for (int u = 1; u < 207; ++u) if (std::gcd(u,207)==1) {
        for (const Row& a : bases) {
            Row r;
            for (int i = 0; i < 13; ++i) r[i] = u*a[i]%207;
            for (int t = 0; t < 207; ++t) {
                unsigned hits = 0;
                for (int x : r) hits |= label[(x+t)%207];
                if (std::popcount(hits) > missing) continue;
                Sites s;
                for (int x : r) s.set((x+t)%207);
                bins[hits].push_back(s);
            }
        }
    }
}

bool canonical(int m) {
    for (int i = 1; i < 11; ++i)
        if (((m >> i) | ((m << (11-i)) & 2047)) < m) return false;
    return true;
}
}

int main(int argc, char** argv) {
    int filter = argc == 3 ? std::stoi(argv[2]) : -1;
    int missing = argc >= 2 ? std::stoi(argv[1]) : 3;
    if (missing < 0 || missing > 4) throw std::invalid_argument("expected 0..4 omissions");
    Row a;
    while (std::cin >> a[0]) {
        for (int i = 1; i < 13; ++i)
            if (!(std::cin >> a[i])) throw std::invalid_argument("short row");
        if (a[0] != 0 || a[12] >= 207 || !std::is_sorted(a.begin(), a.end()))
            throw std::invalid_argument("bad library");
        bases.push_back(a);
    }
    if (bases.size() != 493) throw std::invalid_argument("expected complete library");
    std::cout << "base\tshift\tomitted\tcandidates\tmax_extra\n";
    for (int b = 0; b < int(bases.size()); ++b)
        for (int t = 0; t < 23; ++t) if ((filter < 0 || b == filter) && anchor(bases[b], t)) {
            index_rows(missing);
            for (int m = 0; m < 2048; ++m) {
                int count = std::popcount(unsigned(m));
                if (count > missing || !canonical(m)) continue;
                int left = 4 + count;
                auto& rows = pool[left];
                rows.clear();
                for (int h = m; ; h = (h-1)&m) {
                    rows.insert(rows.end(), bins[h].begin(), bins[h].end());
                    if (!h) break;
                }
                int best = count == 4 ? Clique8{}.solve(rows) : extend(left);
                std::cout << b << '\t' << t << '\t' << m << '\t' << rows.size()
                          << '\t' << best << std::endl;
                if (best == left) return 2; // investigate the surviving case
            }
        }
    std::cerr << "CPU seconds " << double(std::clock())/CLOCKS_PER_SEC << '\n';
}
