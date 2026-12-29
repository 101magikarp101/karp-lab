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
using Pool = std::array<std::uint64_t, limit / 64>;
std::array<Pool, width+1> bySize;
std::array<Pool, limit> belowThree, lexMasks;
std::array<Pool, width> take, omit;

void add(Pool& pool, Mask m) {
    pool[m / 64] |= std::uint64_t(1) << (m % 64);
}

void intersect(Pool& pool, const Pool& other) {
    for (std::size_t w = 0; w < pool.size(); ++w) pool[w] &= other[w];
}

void prepare(bool packed) {
    std::vector<Mask> anchors;
    for (Mask m = 0; m < limit; ++m)
        if (std::popcount(m) == 3) anchors.push_back(m);
    for (Mask m = 0; m < limit; ++m) {
        if (packed) {
            add(bySize[std::popcount(m)], m);
            for (int i = 0; i < width; ++i)
                add(m >> i & 1 ? take[i] : omit[i], m);
            for (Mask t = 0; t < limit; ++t) {
                if (std::popcount(t & m) < 3) add(belowThree[t], m);
                if (!(t & m & ~(m << 1))) add(lexMasks[t], m);
            }
        } else {
            sizeMasks[std::popcount(m)].push_back(m);
            for (int i = 0; i < int(anchors.size()); ++i)
                if ((m & anchors[i]) == anchors[i]) triples[m].set(i);
        }
    }
}

struct Search {
    std::array<int, width> rows{}, cols{};
    std::array<Mask, width> choice{};
    int height = width;
    bool intersections = false;
    std::uint64_t nodes = 0, count = 0;

    std::array<int,width> sameDegreeEnd{};
    bool canonicalPrefix = false;

    bool minimalPrefix(int depth) const {
        std::array<Mask,width> histories{};
        for (int j = 0; j < width; ++j)
            for (int i = 0; i < depth; ++i)
                histories[j] = (histories[j] << 1) | ((choice[i] >> j) & 1);
        for (int i = 0; i < depth; ++i)
            for (int j = i + 1; j < depth && rows[j] == rows[i]; ++j) {
                if (choice[i] == choice[j]) continue;
                auto moved = histories;
                int first = depth-1-i, second = depth-1-j;
                Mask flip = (1u << first) | (1u << second);
                for (Mask& value : moved)
                    if (((value >> first) ^ (value >> second)) & 1) value ^= flip;
                for (int a = 0; a < width; a = sameDegreeEnd[a])
                    std::sort(moved.begin()+a, moved.begin()+sameDegreeEnd[a], std::greater<Mask>());
                for (int r = 0; r < depth; ++r) {
                    Mask mask = 0;
                    for (int c = 0; c < width; ++c)
                        mask |= ((moved[c] >> (depth-1-r)) & 1) << c;
                    if (mask < choice[r]) return false;
                    if (mask > choice[r]) break;
                }
            }
        return true;
    }

    void visitPacked(int depth, Mask tied, Mask lower, const Pool& possible) {
        ++nodes;
        if (canonicalPrefix && (depth == 4 || depth == 6) && !minimalPrefix(depth)) return;
        if (depth == height) {
            ++count;
            for (int i = 0; i < height; ++i)
                std::cout << choice[i] << (i+1 == height ? '\n' : '\t');
            return;
        }
        Pool pool = bySize[rows[depth]];
        intersect(pool, possible);
        intersect(pool, lexMasks[tied]);
        for (int j = 0; j < width; ++j) {
            if (cols[j] > height-depth || cols[j] < 0) return;
            if (cols[j] == 0) intersect(pool, omit[j]);
            if (cols[j] == height-depth) intersect(pool, take[j]);
        }
        bool tiedRow = depth+1 < height && rows[depth+1] == rows[depth];
        for (unsigned w = lower / 64; w < pool.size(); ++w) {
            auto bits = pool[w];
            if (w == lower / 64) bits &= ~std::uint64_t(0) << (lower % 64);
            for (; bits; bits &= bits - 1) {
                Mask m = 64*w + std::countr_zero(bits);
                // A further row cannot share three columns with
                // this row and any row already selected.
                Pool next = possible;
                for (int i = 0; i < depth; ++i) {
                    Mask common = m & choice[i];
                    if (std::popcount(common) >= 3) intersect(next, belowThree[common]);
                }
                choice[depth] = m;
                for (Mask t = m; t; t &= t-1) --cols[std::countr_zero(t)];
                visitPacked(depth+1, tied & ~(m ^ (m << 1)), tiedRow ? m : 0, next);
                for (Mask t = m; t; t &= t-1) ++cols[std::countr_zero(t)];
            }
        }
    }

    void visit(int depth, Mask tied, Mask lower, TripleMask seen, TripleMask twice) {
        ++nodes;
        if (canonicalPrefix && (depth == 4 || depth == 6) && !minimalPrefix(depth)) return;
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
    bool intersections = false, packed = false, canonicalPrefix = false;
    for (int i = 2; i < argc; ++i) {
        std::string_view option = argv[i];
        if (option == "--intersections") intersections = true;
        else if (option == "--packed") packed = true;
        else if (option == "--canonical-prefix") canonicalPrefix = true;
        else throw std::invalid_argument("invalid corner option");
    }
    if ((packed && intersections) || height < 1 || height > width)
        throw std::runtime_error("invalid corner configuration");
    prepare(packed);
    int id = 0;
    while (true) {
        Search job;
        job.height = height;
        job.intersections = intersections;
        job.canonicalPrefix = canonicalPrefix;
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
        if (canonicalPrefix) {
            for (int a = width - 1; a >= 0; --a)
                job.sameDegreeEnd[a] = a + 1 < width && job.cols[a] == job.cols[a+1]
                    ? job.sameDegreeEnd[a+1] : a+1;
        }
        if (packed) job.visitPacked(0, tied, 0, belowThree[0]);
        else job.visit(0, tied, 0, 0, 0);
        std::cerr << id++ << '\t' << job.nodes << '\t' << job.count << std::endl;
    }
}
