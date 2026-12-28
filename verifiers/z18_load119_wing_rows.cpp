// Independent wing check adding corner rows with anchored quadruple bounds.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using Mask = unsigned;
constexpr int width = 11, limit = 1 << width, words = limit / 64;
using Pool = std::array<std::uint64_t, words>;
std::array<Pool, limit> one, two, three, six, lex;
std::array<Pool, width + 1> sizes;
std::array<Pool, width> take, omit;

void add(Pool& pool, Mask m) {
    pool[m / 64] |= std::uint64_t(1) << (m % 64);
}
void intersect(Pool& a, const Pool& b) {
    for (int w = 0; w < words; ++w) a[w] &= b[w];
}
void prepare() {
    for (Mask m = 0; m < limit; ++m) {
        int degree = std::popcount(m);
        if (degree < 3 || degree > 7) continue;
        add(sizes[degree], m);
        for (int i = 0; i < width; ++i) add(m >> i & 1 ? take[i] : omit[i], m);
        for (Mask s = 0; s < limit; ++s) {
            int overlap = std::popcount(s & m);
            if (overlap < 1) add(one[s], m);
            if (overlap < 2) add(two[s], m);
            if (overlap < 3) add(three[s], m);
            if (overlap < 6) add(six[s], m);
            if (!(s & m & ~(m << 1))) add(lex[s], m);
        }
    }
}

struct Search {
    std::array<Mask, width> wingRows{}, rows{};
    std::array<int, width> low{}, high{}, minSuffix{}, maxSuffix{}, columns{};
    std::uint64_t nodes = 0;

    bool visit(int n, int remaining, Mask tied, const Pool& possible) {
        ++nodes;
        int left = width - n;
        Pool choices = possible;
        for (int j = 0; j < width; ++j) {
            if (columns[j] > 7 || columns[j] + left < 3) return false;
            if (columns[j] == 7) intersect(choices, omit[j]);
            if (columns[j] + left == 3) intersect(choices, take[j]);
        }
        if (!left) return remaining == 0;
        for (int i = 1; i < width; ++i)
            for (int j = 0; j < i; ++j) {
                Mask pair = (1u << i) | (1u << j);
                int common = 0;
                for (int r = 0; r < n; ++r) common += (rows[r] & pair) == pair;
                if (common == 5) intersect(choices, two[pair]);
            }
        intersect(choices, lex[tied]);
        for (int i = 2; i < n; ++i)
            for (int j = 1; j < i; ++j)
                for (int k = 0; k < j; ++k) {
                    int wings = std::popcount(wingRows[n] & wingRows[i] & wingRows[j] & wingRows[k]);
                    if (!wings) continue;
                    Mask block = rows[i] & rows[j] & rows[k];
                    if (wings == 2) intersect(choices, one[block]);
                    else intersect(choices, two[block]);
                }
        int floor = low[n], ceil = high[n];
        if (n + 1 < width) {
            floor = std::max(floor, remaining - maxSuffix[n+1]);
            ceil = std::min(ceil, remaining - minSuffix[n+1]);
        } else {
            floor = std::max(floor, remaining);
            ceil = std::min(ceil, remaining);
        }
        for (int d = floor; d <= ceil; ++d)
            for (int w = 0; w < words; ++w)
                for (auto bits = choices[w] & sizes[d][w]; bits; bits &= bits - 1) {
                    Mask m = w * 64 + std::countr_zero(bits);
                    rows[n] = m;
                    for (Mask b = m; b; b &= b - 1) ++columns[std::countr_zero(b)];
                    Pool next = possible;
                    intersect(next, six[m]);
                    for (int i = 0; i < n; ++i)
                        if (std::popcount(m & rows[i]) >= 3) intersect(next, three[m & rows[i]]);
                    if (visit(n + 1, remaining - d, tied & ~(m ^ (m << 1)), next)) return true;
                    for (Mask b = m; b; b &= b - 1) --columns[std::countr_zero(b)];
                }
        return false;
    }

    bool run(const std::array<Mask,6>& wing) {
        int weight = 108;
        for (int j = 0; j < 6; ++j) {
            if (wing[j] >= limit) throw std::invalid_argument("invalid wing");
            weight -= std::popcount(wing[j]);
            for (int i = 0; i < width; ++i) wingRows[i] |= ((wing[j] >> i) & 1) << j;
        }
        for (int i = 0; i < width; ++i) {
            auto score = [&](Mask a) {
                int value = std::popcount(a);
                for (int j = 0; j < i; ++j) value += std::popcount(a & wingRows[j]);
                return value;
            };
            auto best = std::max_element(wingRows.begin()+i, wingRows.end(),
                [&](Mask a, Mask b) { return score(a) < score(b); });
            std::iter_swap(wingRows.begin()+i, best);
        }
        for (int i = width - 1; i >= 0; --i) {
            int wingDegree = std::popcount(wingRows[i]);
            low[i] = std::max(3, 9 - wingDegree);
            high[i] = std::min(7, 11 - wingDegree);
            if (low[i] > high[i]) return false;
            minSuffix[i] = low[i] + (i + 1 == width ? 0 : minSuffix[i+1]);
            maxSuffix[i] = high[i] + (i + 1 == width ? 0 : maxSuffix[i+1]);
        }
        return visit(0, weight, limit - 2, one[0]);
    }
};
}

int main() {
    prepare();
    std::array<Mask, 6> wing;
    int index = 0;
    while (std::cin >> wing[0]) {
        for (int i = 1; i < 6; ++i)
            if (!(std::cin >> wing[i])) throw std::invalid_argument("incomplete wing");
        Search check;
        bool possible = check.run(wing);
        std::cout << index++ << '\t' << check.nodes << '\t' << possible << std::endl;
    }
}
