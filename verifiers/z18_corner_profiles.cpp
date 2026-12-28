// Exhaustive 10 by 10 corner check with column-triple incidence masks.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using Mask = unsigned;
using TripleMask = __uint128_t;
constexpr int width = 10;
constexpr Mask limit = 1u << width;
std::array<TripleMask, limit> triples{};
std::vector<Mask> sizeMasks[width+1];

void prepare() {
    std::vector<Mask> anchors;
    for (Mask m = 0; m < limit; ++m)
        if (std::popcount(m) == 3) anchors.push_back(m);
    for (Mask m = 0; m < limit; ++m) {
        sizeMasks[std::popcount(m)].push_back(m);
        for (int i = 0; i < int(anchors.size()); ++i)
            if ((m & anchors[i]) == anchors[i]) triples[m] |= TripleMask(1) << i;
    }
}

struct Search {
    std::array<int, width> rows{}, cols{};
    std::array<Mask, width> choice{};
    std::uint64_t nodes = 0, count = 0;

    void visit(int depth, Mask tied, Mask lower, TripleMask seen, TripleMask twice) {
        ++nodes;
        if (depth == width) {
            ++count;
            for (int i = 0; i < width; ++i)
                std::cout << choice[i] << (i+1 == width ? '\n' : '\t');
            return;
        }
        Mask required = 0, available = 0;
        for (int j = 0; j < width; ++j) {
            if (cols[j] > width-depth || cols[j] < 0) return;
            if (cols[j]) available |= 1u << j;
            if (cols[j] == width-depth) required |= 1u << j;
        }
        for (Mask m : sizeMasks[rows[depth]]) {
            if (m < lower || (m & available) != m || (m & required) != required) continue;
            if ((m & tied & ~(m << 1)) || (triples[m] & twice)) continue;
            choice[depth] = m;
            for (Mask t = m; t; t &= t-1) --cols[std::countr_zero(t)];
            bool tiedRow = depth+1 < width && rows[depth+1] == rows[depth];
            visit(depth+1, tied & ~(m ^ (m << 1)), tiedRow ? m : 0,
                  seen | triples[m], twice | (seen & triples[m]));
            for (Mask t = m; t; t &= t-1) ++cols[std::countr_zero(t)];
        }
    }
};

template<class Sequence>
bool valid(Sequence& seq) {
    return std::is_sorted(seq.rbegin(), seq.rend()) &&
           std::all_of(seq.begin(), seq.end(), [](int x) { return 0 <= x && x <= width; });
}
}

int main() {
    prepare();
    int id = 0;
    while (true) {
        Search job;
        if (!(std::cin >> job.rows[0])) break;
        for (int i = 1; i < width; ++i)
            if (!(std::cin >> job.rows[i])) throw std::runtime_error("missing row degree");
        for (int& x : job.cols)
            if (!(std::cin >> x)) throw std::runtime_error("missing column degree");
        if (!valid(job.rows) || !valid(job.cols)) throw std::runtime_error("invalid degrees");
        if (std::accumulate(job.rows.begin(), job.rows.end(), 0) !=
            std::accumulate(job.cols.begin(), job.cols.end(), 0))
            throw std::runtime_error("unequal totals");
        Mask tied = 0;
        for (int i = 1; i < width; ++i)
            if (job.cols[i] == job.cols[i-1]) tied |= 1u << i;
        job.visit(0, tied, 0, 0, 0);
        std::cerr << id++ << '\t' << job.nodes << '\t' << job.count << std::endl;
    }
}
