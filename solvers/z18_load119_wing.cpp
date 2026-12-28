// Necessary completion test for a fixed wing at a degree-12 edge.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>

namespace {
using Mask = unsigned;
constexpr int width = 11, limit = 1 << width, words = limit / 64;
using Pool = std::array<std::uint64_t, words>;

std::array<Pool, limit> belowThree, belowFour, belowSix;
std::array<Pool, width> contains, omits;
std::array<Pool, width + 1> bySize;

void add(Pool& pool, Mask m) {
    pool[m / 64] |= std::uint64_t(1) << (m % 64);
}

void retain(Pool& pool, const Pool& allowed) {
    for (int i = 0; i < words; ++i) pool[i] &= allowed[i];
}

void prepare() {
    for (Mask m = 0; m < limit; ++m) {
        int size = std::popcount(m);
        if (size < 3 || size > 7) continue;
        add(bySize[size], m);
        for (int column = 0; column < width; ++column) {
            auto& pool = m >> column & 1 ? contains[column] : omits[column];
            add(pool, m);
        }
        for (Mask s = 0; s < limit; ++s) {
            int overlap = std::popcount(m & s);
            if (overlap < 3) add(belowThree[s], m);
            if (overlap < 4) add(belowFour[s], m);
            if (overlap < 6) add(belowSix[s], m);
        }
    }
}

struct Search {
    std::array<Mask, 6> wing{};
    std::array<Mask, width> corner{};
    std::array<int, width> minimum{}, maximum{};
    std::uint64_t nodes = 0, count = 0;
    bool listAll = false;
    std::array<Pool, limit> compatible;
    std::array<bool, limit> prepared{};

    // This part of the filter depends only on the fixed wing and
    // the newly selected column. Reuse it across search prefixes.
    const Pool& after(Mask m) {
        auto& pool = compatible[m];
        if (!prepared[m]) {
            pool = belowSix[m];
            for (Mask w : wing)
                if (std::popcount(w & m) >= 4) retain(pool, belowFour[w & m]);
            prepared[m] = true;
        }
        return pool;
    }

    bool visit(int depth, int weight, int cap, Mask least, const Pool& available) {
        ++nodes;
        int left = width - depth;
        if (!left) {
            if (weight != 0 || std::any_of(minimum.begin(), minimum.end(),
                                           [](int need) { return need > 0; })) return false;
            ++count;
            for (Mask m : wing) std::cout << m << '\t';
            for (Mask m : corner) std::cout << m << '\t';
            std::cout << '\n';
            return !listAll;
        }
        Pool candidates = available;
        int need = 0, room = 0;
        for (int i = 0; i < width; ++i) {
            if (minimum[i] > left || maximum[i] < 0) return false;
            if (minimum[i] == left) retain(candidates, contains[i]);
            if (maximum[i] == 0) retain(candidates, omits[i]);
            need += std::max(0, minimum[i]);
            room += std::min(left, maximum[i]);
        }
        if (weight < need || weight > room) return false;
        // Columns with six or seven marks cannot repeat because
        // their intersection would exceed five. Bound the marks
        // above a baseline of five by counting distinct choices.
        if (left >= 2 && weight > 5 * left) {
            int spare = left;
            int maximumWeight = 5 * left;
            for (int d = cap; d > 5 && spare; --d) {
                int count = 0;
                Mask start = d == cap ? least : 0;
                for (int w = start / 64; w < words && count < spare; ++w) {
                    auto bits = candidates[w] & bySize[d][w];
                    if (w == int(start / 64)) bits &= ~std::uint64_t(0) << (start % 64);
                    count += std::popcount(bits);
                }
                int take = std::min(spare, count);
                maximumWeight += take * (d - 5);
                spare -= take;
            }
            if (weight > maximumWeight) return false;
        }
        int low = std::max(3, (weight + left - 1) / left);
        for (int d = std::min(cap, weight - 3 * (left - 1)); d >= low; --d) {
            Mask begin = d == cap ? least : 0;
            for (int i = begin / 64; i < words; ++i) {
                auto bits = candidates[i] & bySize[d][i];
                if (i == int(begin / 64)) bits &= ~std::uint64_t(0) << (begin % 64);
                for (; bits; bits &= bits - 1) {
                    Mask m = i * 64 + std::countr_zero(bits);
                    corner[depth] = m;
                    Pool next = candidates;
                    retain(next, after(m));
                    for (int j = 0; j < depth; ++j)
                        if (std::popcount(corner[j] & m) >= 3)
                            retain(next, belowThree[corner[j] & m]);
                    for (Mask b = m; b; b &= b - 1) {
                        int row = std::countr_zero(b);
                        --minimum[row];
                        --maximum[row];
                    }
                    if (visit(depth + 1, weight - d, d, m, next)) return true;
                    for (Mask b = m; b; b &= b - 1) {
                        int row = std::countr_zero(b);
                        ++minimum[row];
                        ++maximum[row];
                    }
                }
            }
        }
        return false;
    }

    bool run() {
        for (int i = 0; i < width; ++i) {
            int size = 0;
            for (Mask w : wing) size += w >> i & 1;
            minimum[i] = 9 - size;
            maximum[i] = std::min(7, 11 - size);
            if (minimum[i] > maximum[i]) return false;
        }
        Pool candidates = belowThree[0];
        for (int i = 0; i < 6; ++i)
            for (int j = 0; j < i; ++j)
                retain(candidates, belowFour[wing[i] & wing[j]]);
        int weight = 108;
        for (Mask m : wing) weight -= std::popcount(m);
        return visit(0, weight, 7, 0, candidates);
    }
};
}

int main(int argc, char** argv) {
    bool listAll = argc == 2 && std::string_view(argv[1]) == "--list";
    if (argc > 1 && !listAll)
        throw std::invalid_argument("usage: z18_load119_wing [--list]");
    prepare();
    int index = 0;
    while (true) {
        Search search;
        if (!(std::cin >> search.wing[0])) break;
        for (int i = 1; i < 6; ++i)
            if (!(std::cin >> search.wing[i])) throw std::runtime_error("incomplete wing");
        int weight = 0;
        for (Mask m : search.wing) {
            int degree = std::popcount(m);
            if (m >= limit || degree < 4 || degree > 8)
                throw std::runtime_error("invalid wing degree");
            weight += degree;
        }
        if (weight < 39 || weight > 45) throw std::runtime_error("invalid wing weight");
        for (int i = 0; i < 6; ++i)
            for (int j = 0; j < i; ++j)
                for (int k = 0; k < j; ++k)
                    if (std::popcount(search.wing[i] & search.wing[j] & search.wing[k]) > 3)
                        throw std::runtime_error("wing contains four common rows");
        search.listAll = listAll;
        search.run();
        std::cerr << index++ << '\t' << search.nodes << '\t' << search.count << std::endl;
    }
}
