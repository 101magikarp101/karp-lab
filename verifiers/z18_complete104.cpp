// Independent completion check for load 104 using four-row capacities.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Mask = unsigned;
constexpr int rows = 17, limit = 1 << rows;
constexpr int count = 40392, quads = 2380, words = (count + 63) / 64;
using Pool = std::array<std::uint64_t, words>;
std::array<Mask, count> masks;
std::array<int, 15> offset{};
std::array<Pool, quads> avoid;
std::array<std::vector<std::uint16_t>, count> contained;

void retain(Pool& pool, const Pool& other) {
    for (int w = 0; w < words; ++w) pool[w] &= other[w];
}

void prepare() {
    std::array<std::uint16_t, limit> index{};
    int q = 0;
    for (Mask m = 0; m < limit; ++m)
        if (std::popcount(m) == 4) index[m] = q++;
    int n = 0;
    for (int degree = 10; degree <= 13; ++degree) {
        offset[degree] = n;
        for (Mask m = 0; m < limit; ++m) if (std::popcount(m) == degree) {
            masks[n] = m;
            for (Mask a = m; a; a &= a - 1)
                for (Mask b = a & (a - 1); b; b &= b - 1)
                    for (Mask c = b & (b - 1); c; c &= c - 1)
                        for (Mask d = c & (c - 1); d; d &= d - 1) {
                            auto id = index[(a & -a) | (b & -b) | (c & -c) | (d & -d)];
                            contained[n].push_back(id);
                            avoid[id][n / 64] |= std::uint64_t(1) << (n % 64);
                        }
            ++n;
        }
    }
    offset[14] = n;
    if (n != count || q != quads) throw std::logic_error("bad mask counts");
    for (auto& pool : avoid)
        for (auto& word : pool) word = ~word;
}

struct Search {
    std::array<unsigned char, quads> capacity{};
    std::array<Mask, 8> selected{};
    std::uint64_t nodes = 0;

    bool visit(const std::array<int, 8>& degrees, int depth, int lower, const Pool& live) {
        ++nodes;
        if (depth == 8) return true;
        int degree = degrees[depth], first = offset[degree] + lower, end = offset[degree+1];
        for (int w = first / 64; w * 64 < end; ++w) {
            auto bits = live[w];
            if (w == first / 64) bits &= ~std::uint64_t(0) << (first % 64);
            if (w == (end - 1) / 64 && end % 64) bits &= (std::uint64_t(1) << (end % 64)) - 1;
            for (; bits; bits &= bits - 1) {
                int i = 64 * w + std::countr_zero(bits);
                selected[depth] = masks[i];
                Pool next = live;
                for (int q : contained[i])
                    if (--capacity[q] == 0) retain(next, avoid[q]);
                int next_lower = depth + 1 < 8 && degrees[depth+1] == degree
                    ? i - offset[degree] : 0;
                if (visit(degrees, depth + 1, next_lower, next)) return true;
                for (int q : contained[i]) ++capacity[q];
            }
        }
        return false;
    }

    bool run(const std::array<Mask, rows>& core) {
        Pool live;
        live.fill(~std::uint64_t(0));
        int q = 0;
        for (Mask m = 0; m < limit; ++m) if (std::popcount(m) == 4) {
            Mask common = 1023;
            for (Mask b = m; b; b &= b - 1) common &= core[std::countr_zero(b)];
            int degree = std::popcount(common);
            if (degree > 3) throw std::invalid_argument("invalid core");
            capacity[q] = 3 - degree;
            if (!capacity[q]) retain(live, avoid[q]);
            ++q;
        }
        constexpr std::array profiles{
            std::array{13, 10, 10, 10, 10, 10, 10, 10},
            std::array{12, 11, 10, 10, 10, 10, 10, 10},
            std::array{11, 11, 11, 10, 10, 10, 10, 10},
        };
        for (const auto& profile : profiles)
            if (visit(profile, 0, 0, live)) return true;
        return false;
    }
};
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("usage: check_complete104 output");
    prepare();
    std::array<Mask, rows> core;
    int index = 0;
    while (std::cin >> core[0]) {
        for (int i = 1; i < rows; ++i)
            if (!(std::cin >> core[i])) throw std::invalid_argument("incomplete core");
        int weight = 0;
        for (Mask m : core) {
            if (m >= 1024) throw std::invalid_argument("expected ten-bit rows");
            weight += std::popcount(m);
        }
        if (weight != 104) throw std::invalid_argument("expected load 104");
        for (int i = 2; i < rows; ++i)
            for (int j = 1; j < i; ++j)
                for (int k = 0; k < j; ++k)
                    if (std::popcount(core[i] & core[j] & core[k]) >= 4)
                        throw std::invalid_argument("forbidden rectangle through the anchor");
        Search search;
        bool solved = search.run(core);
        std::cout << index++ << '\t' << search.nodes << '\t' << solved << '\n';
        if (!solved) continue;
        std::ofstream file(argv[1]);
        file << "111111111100000000\n";
        for (int i = 0; i < rows; ++i) {
            for (int j = 0; j < 10; ++j) file << (core[i] >> j & 1);
            for (Mask column : search.selected) file << (column >> i & 1);
            file << '\n';
        }
        return 0;
    }
    if (!std::cin.eof()) throw std::invalid_argument("invalid core input");
}
