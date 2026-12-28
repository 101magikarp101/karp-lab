// Exhaustive 10 by 10 corner check with column-triple incidence masks.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Mask = unsigned;
#ifndef CORNER_WIDTH
#define CORNER_WIDTH 10
#endif
constexpr int width = CORNER_WIDTH;
using TripleMask = std::bitset<width * (width - 1) * (width - 2) / 6>;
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
            if ((m & anchors[i]) == anchors[i]) triples[m].set(i);
    }
}

struct Search {
    std::array<int, width> rows{}, cols{};
    std::array<Mask, width> choice{};
    int height = width;
    bool intersections = false;
    std::uint64_t nodes = 0, count = 0;

    void visit(int depth, Mask tied, Mask lower, TripleMask seen, TripleMask twice) {
        ++nodes;
        if (depth == height) {
            ++count;
            for (int i = 0; i < height; ++i)
                std::cout << choice[i] << (i+1 == height ? '\n' : '\t');
            return;
        }
        Mask required = 0, available = 0;
        for (int j = 0; j < width; ++j) {
            if (cols[j] > height-depth || cols[j] < 0) return;
            if (cols[j]) available |= 1u << j;
            if (cols[j] == height-depth) required |= 1u << j;
        }
        for (Mask m : sizeMasks[rows[depth]]) {
            if (m < lower || (m & available) != m || (m & required) != required) continue;
            if (m & tied & ~(m << 1)) continue;
            if (intersections) {
                bool allowed = true;
                for (int i = 0; i < depth && allowed; ++i)
                    for (int j = 0; j < i && allowed; ++j)
                        allowed = std::popcount(m & choice[i] & choice[j]) < 3;
                if (!allowed) continue;
            } else if ((triples[m] & twice).any()) {
                continue;
            }
            choice[depth] = m;
            for (Mask t = m; t; t &= t-1) --cols[std::countr_zero(t)];
            bool tiedRow = depth+1 < height && rows[depth+1] == rows[depth];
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

int main(int argc, char** argv) {
    int height = argc > 1 ? std::stoi(argv[1]) : width;
    bool intersections = argc == 3 && std::string_view(argv[2]) == "--intersections";
    if ((argc > 2 && !intersections) || height < 1 || height > width)
        throw std::runtime_error("invalid corner height");
    prepare();
    int id = 0;
    while (true) {
        Search job;
        job.height = height;
        job.intersections = intersections;
        if (!(std::cin >> job.rows[0])) break;
        for (int i = 1; i < height; ++i)
            if (!(std::cin >> job.rows[i])) throw std::runtime_error("missing row degree");
        for (int& x : job.cols)
            if (!(std::cin >> x)) throw std::runtime_error("missing column degree");
        if (!valid(job.rows) || !valid(job.cols) || job.cols.front() > height) throw std::runtime_error("invalid degrees");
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
