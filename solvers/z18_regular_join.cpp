// Complete the seven by seven block once both strips are given.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Mask = unsigned;
constexpr int n = 18, coreWidth = 10, stripWidth = 7;
constexpr Mask oldColumns = (1u << 11) - 1;

struct Search {
    std::array<Mask, n> rows{};
    std::array<int, stripWidth> deficit{};
    std::array<std::vector<Mask>, stripWidth> options;
    std::uint64_t visits = 0;

    bool legal(Mask row, int depth) const {
        for (int i = 0; i < depth; ++i) {
            Mask first = row & rows[i];
            if (std::popcount(first) < 4) continue;
            for (int j = 0; j < i; ++j) {
                Mask second = first & rows[j];
                if (std::popcount(second) < 4) continue;
                for (int k = 0; k < j; ++k)
                    if (std::popcount(second & rows[k]) >= 4) return false;
            }
        }
        return true;
    }

    bool visit(int index) {
        ++visits;
        if (index == stripWidth)
            return std::all_of(deficit.begin(), deficit.end(), [](int d) { return d == 0; });
        Mask required = 0, available = 0;
        int left = stripWidth - index;
        for (int i = 0; i < stripWidth; ++i) {
            if (deficit[i] < 0 || deficit[i] > left) return false;
            if (deficit[i] == left) required |= 1u << i;
            if (deficit[i] > 0) available |= 1u << i;
        }
        for (Mask mask : options[index]) {
            Mask wing = mask >> 11;
            if ((wing & required) != required || (wing & available) != wing) continue;
            if (!legal(mask, 11 + index)) continue;
            rows[11 + index] = mask;
            for (Mask r = wing; r; r &= r-1) --deficit[std::countr_zero(r)];
            if (visit(index + 1)) return true;
            for (Mask r = wing; r; r &= r-1) ++deficit[std::countr_zero(r)];
        }
        return false;
    }

    bool run(const std::array<Mask, coreWidth>& corner,
             const std::array<Mask, stripWidth>& right, const std::array<Mask, stripWidth>& bottom) {
        rows[0] = oldColumns;
        for (int i = 0; i < coreWidth; ++i)
            rows[i+1] = 1u | (corner[i] << 1);
        for (int j = 0; j < stripWidth; ++j) {
            for (int i = 0; i < coreWidth; ++i)
                if ((right[j] >> i) & 1) rows[i+1] |= 1u << (11+j);
            deficit[j] = 11 - std::popcount(right[j]);
        }
        for (int i = 0; i < 11; ++i)
            if (std::popcount(rows[i]) != 11 || !legal(rows[i], i)) return false;
        for (int j = 0; j < coreWidth; ++j) {
            int count = 0;
            for (Mask m : rows) count += (m >> (j+1)) & 1;
            for (Mask m : bottom) count += (m >> j) & 1;
            if (count != 11) return false;
        }
        for (int i = 0; i < stripWidth; ++i) {
            Mask fixed = bottom[i] << 1;
            int target = 11 - std::popcount(bottom[i]);
            for (Mask suffix = 0; suffix < (1u << stripWidth); ++suffix) {
                if (std::popcount(suffix) != target) continue;
                Mask candidate = fixed | (suffix << 11);
                if (legal(candidate, 11)) options[i].push_back(candidate);
            }
            if (options[i].empty()) return false;
        }
        // Assign the bottom rows with the fewest choices first.
        std::stable_sort(options.begin(), options.end(),
                         [](const auto& a, const auto& b){ return a.size() < b.size(); });
        return visit(0);
    }
};

template<std::size_t N>
void readRest(std::array<Mask, N>& list, std::size_t start = 0) {
    for (std::size_t i = start; i < N; ++i)
        if (!(std::cin >> list[i]) || list[i] >= 1u << coreWidth)
            throw std::runtime_error("expected ten-bit masks");
}
}

int main() {
    std::array<Mask, coreWidth> corner;
    int id = 0;
    while (std::cin >> corner[0]) {
        if (corner[0] >= 1u << coreWidth) throw std::runtime_error("invalid corner");
        readRest(corner, 1);
        std::array<Mask, stripWidth> right, bottom;
        readRest(right);
        readRest(bottom);
        Search search;
        bool found = search.run(corner, right, bottom);
        std::cerr << id++ << '\t' << search.visits << '\t' << found << std::endl;
        if (found) {
            for (Mask row : search.rows) {
                for (int j = 0; j < n; ++j) std::cout << ((row >> j) & 1);
                std::cout << '\n';
            }
            return 0;
        }
    }
}
