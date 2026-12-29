// Keep a weight-56 strip only when its fixed anchor is a least eligible row.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <tuple>

namespace {
constexpr int height = 11, width = 17;
using Mask = unsigned;
using Rows = std::array<Mask,height>;

struct Anchor {
    int weight = 0, penalty = 0;
    std::array<int,height-1> rowDegrees{}, columnDegrees{};

    auto rank() const { return std::tie(penalty, rowDegrees, columnDegrees); }
};

Anchor describe(const Rows& rows, const std::array<int,width>& counts, int anchor) {
    Anchor result;
    int index = 0;
    for (Mask m = rows[anchor]; m; m &= m-1) {
        int d = counts[std::countr_zero(m)];
        result.weight += d - 1;
        result.penalty += (d-6)*(d-7);
        result.columnDegrees[index++] = d-1;
    }
    index = 0;
    for (int i = 0; i < height; ++i) if (i != anchor)
        result.rowDegrees[index++] = std::popcount(rows[i] & rows[anchor]);
    std::sort(result.rowDegrees.rbegin(), result.rowDegrees.rend());
    std::sort(result.columnDegrees.rbegin(), result.columnDegrees.rend());
    return result;
}

bool retain(const std::array<Mask,17>& input) {
    Rows rows{};
    rows[0] = 1023;
    for (int i = 0; i < 10; ++i) {
        rows[i+1] = input[i];
        for (int j = 0; j < 7; ++j)
            rows[i+1] |= ((input[10+j] >> i) & 1) << (10+j);
        if (std::popcount(rows[i+1]) != 10) throw std::invalid_argument("incorrect strip row size");
    }
    std::array<int,width> counts{};
    for (Mask row : rows)
        for (Mask m = row; m; m &= m-1) ++counts[std::countr_zero(m)];
    Anchor first = describe(rows, counts, 0);
    for (int i = 1; i < height; ++i) {
        Anchor next = describe(rows, counts, i);
        if (next.weight > first.weight) throw std::invalid_argument("anchor not maximal");
        if (next.weight == first.weight && next.rank() < first.rank()) return false;
    }
    return true;
}
}

int main() {
    std::array<Mask,17> input;
    std::uint64_t cases = 0, kept = 0;
    while (std::cin >> input[0]) {
        if (input[0] >= 1024) throw std::invalid_argument("invalid corner mask");
        for (int i = 1; i < 17; ++i)
            if (!(std::cin >> input[i]) || input[i] >= 1024) throw std::invalid_argument("invalid mask");
        ++cases;
        if (!retain(input)) continue;
        ++kept;
        for (int i = 0; i < 17; ++i) std::cout << input[i] << (i == 16 ? '\n' : '\t');
    }
    std::cerr << cases << '\t' << kept << '\n';
}
