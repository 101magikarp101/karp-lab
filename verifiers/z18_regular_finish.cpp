// Independent regular completion check using capacity counters for
// column quadruples and a least-frequency unsatisfied column.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Mask = unsigned;
constexpr int width = 17, limit = 1 << width;
std::array<int, limit> id{};
std::vector<int> subsets[limit];

void prepare() {
    int used = 0;
    for (Mask q = 0; q < limit; ++q)
        if (std::popcount(q) == 4) id[q] = used++;
    for (Mask m = 0; m < limit; ++m) {
        if (std::popcount(m) < 10 || std::popcount(m) > 11) continue;
        for (Mask a = m; a; a &= a-1)
            for (Mask b = a & (a-1); b; b &= b-1)
                for (Mask c = b & (b-1); c; c &= c-1)
                    for (Mask d = c & (c-1); d; d &= d-1)
                        subsets[m].push_back(id[(a&-a) | (b&-b) | (c&-c) | (d&-d)]);
    }
}

struct Check {
    std::array<int, width> needed{};
    std::array<unsigned char, 2380> loads{};
    std::vector<Mask> buffers[8];
    std::uint64_t nodes = 0;

    bool canAdd(Mask row) {
        for (int i : subsets[row]) if (loads[i] == 3) return false;
        return true;
    }

    bool search(int left) {
        ++nodes;
        if (!left) return true;
        int total = 0;
        Mask required = 0, banned = 0;
        for (int j = 0; j < width; ++j) {
            if (needed[j] < 0 || needed[j] > left) return false;
            total += needed[j];
            if (needed[j] == left) required |= 1u << j;
            if (needed[j] == 0) banned |= 1u << j;
        }
        if (total != 11 * left) throw std::logic_error("bad residual weight");
        int frequencies[width]{};
        auto& live = buffers[left-1];
        live.clear();
        for (Mask row : buffers[left]) {
            if ((row & required) != required || (row & banned) || !canAdd(row)) continue;
            live.push_back(row);
            for (Mask m = row; m; m &= m-1) ++frequencies[std::countr_zero(m)];
        }
        int pivot = -1;
        for (int j = 0; j < width; ++j) if (needed[j]) {
            if (!frequencies[j]) return false;
            if (pivot == -1 || frequencies[j] < frequencies[pivot]) pivot = j;
        }
        if (pivot < 0) throw std::logic_error("missing pivot");
        for (Mask row : live) {
            if (!(row >> pivot & 1)) continue;
            for (int i : subsets[row]) ++loads[i];
            for (Mask m = row; m; m &= m-1) --needed[std::countr_zero(m)];
            if (search(left-1)) return true;
            for (Mask m = row; m; m &= m-1) ++needed[std::countr_zero(m)];
            for (int i : subsets[row]) --loads[i];
        }
        return false;
    }

    bool run(const std::array<Mask, 10>& corner, const std::array<Mask, 7>& wing) {
        needed.fill(11);
        for (int i = 0; i < 10; ++i) --needed[i]; // Anchor row.
        Mask base = (1u << 10) - 1;
        for (int i : subsets[base]) ++loads[i];
        for (int i = 0; i < 10; ++i) {
            Mask row = corner[i];
            for (int j = 0; j < 7; ++j)
                if (wing[j] >> i & 1) row |= 1u << (10+j);
            if (std::popcount(row) != 10 || !canAdd(row))
                throw std::runtime_error("invalid fixed strip");
            for (Mask m = row; m; m &= m-1) --needed[std::countr_zero(m)];
            for (int q : subsets[row]) ++loads[q];
        }
        for (Mask m = 0; m < limit; ++m)
            if (std::popcount(m) == 11 && canAdd(m)) buffers[7].push_back(m);
        return search(7);
    }
};

template<std::size_t N>
void rest(std::array<Mask, N>& masks, std::size_t first) {
    for (std::size_t i = first; i < N; ++i)
        if (!(std::cin >> masks[i]) || masks[i] >= 1024) throw std::runtime_error("invalid mask");
}
}

int main() {
    prepare();
    int i = 0;
    std::array<Mask, 10> corner;
    while (std::cin >> corner[0]) {
        if (corner[0] >= 1024) throw std::runtime_error("invalid corner");
        rest(corner, 1);
        std::array<Mask, 7> wing;
        rest(wing, 0);
        Check c;
        bool found = c.run(corner, wing);
        std::cout << i++ << '\t' << c.nodes << '\t' << found << std::endl;
        if (found) return 1;
    }
}
