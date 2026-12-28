// Count completions of the ten corner rows across the seven other
// columns. The anchor column itself contains all ten rows.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = unsigned;
constexpr int width = 10, wing = 7;
constexpr Mask full = (1u << width) - 1;
struct Search {
    std::array<Mask, width> core{};
    std::array<Mask, wing> added{};
    std::array<int, width> deficit{};
    std::array<int, width> edgeWeight{};
    bool compatible[1u << width]{};
    std::uint64_t solutions = 0, nodes = 0;
    int weight;
    bool firstOnly = false;
    std::array<std::vector<Mask>, wing+1> frames;
    unsigned char counts[1u << width]{};

    void visit(int depth, const std::vector<Mask>& options) {
        ++nodes;
        if (depth == wing) {
            if (std::all_of(deficit.begin(), deficit.end(), [](int d) { return d == 0; }))
                ++solutions;
            return;
        }
        Mask required = 0, available = 0;
        int sum = 0, left = wing - depth;
        for (int i = 0; i < width; ++i) {
            if (deficit[i] < 0 || deficit[i] > left) return;
            // Every wing column has at least four marks in the strip.
            // Its contributions to each adjacent edge weight are >= 3.
            if (edgeWeight[i] + 3 * deficit[i] > weight) return;
            sum += deficit[i];
            if (deficit[i]) available |= 1u << i;
            if (deficit[i] == left) required |= 1u << i;
        }
        if (left == 1) {
            if (!std::binary_search(options.begin(), options.end(), required)) return;
            int size = counts[required];
            for (Mask r=required; r; r&=r-1)
                if (edgeWeight[std::countr_zero(r)] + size - 1 > weight) return;
            added[depth] = required;
            ++solutions;
            return;
        }
        for (Mask m : options) {
            if (firstOnly && solutions) return;
            int size = counts[m];
            if (size * left > sum || size > sum - 4 * (left - 1)) continue;
            if ((m & available) != m || (m & required) != required) continue;
            added[depth] = m;
            bool goodWeight = true;
            for (Mask r = m; r; r &= r - 1) {
                int i = std::countr_zero(r);
                --deficit[i];
                edgeWeight[i] += size - 1;
                goodWeight &= edgeWeight[i] + 3 * deficit[i] <= weight;
            }
            auto& next = frames[depth+1];
            next.clear();
            if (goodWeight && left > 1) {
                for (Mask candidate : options) {
                    if (counts[candidate] < size || (counts[candidate] == size && candidate < m))
                        continue;
                    Mask shared = m & candidate;
                    bool good = compatible[shared];
                    for (int i = 0; i < depth && good; ++i)
                        if (std::popcount(shared & added[i]) >= 4) good = false;
                    if (good) next.push_back(candidate);
                }
            }
            if (goodWeight) visit(depth + 1, next);
            for (Mask r = m; r; r &= r - 1) {
                int i = std::countr_zero(r);
                ++deficit[i];
                edgeWeight[i] -= size - 1;
            }
        }
    }

    void run(const std::array<Mask, width>& rows) {
        weight = 0;
        for (int i = 0; i < width; ++i) {
            if (rows[i] > full) throw std::runtime_error("invalid corner mask");
            int d = std::popcount(rows[i]);
            weight += d;
            deficit[i] = width - d;
            for (int j = 0; j < width; ++j)
                if (rows[i] & (1u << j)) core[j] |= 1u << i;
        }
        // For an edge from a top row to the anchor column, each
        // neighbouring corner column contributes its corner degree.
        for (int i = 0; i < width; ++i)
            for (Mask m = rows[i]; m; m &= m - 1)
                edgeWeight[i] += std::popcount(core[std::countr_zero(m)]);
        for (Mask shared = 0; shared <= full; ++shared) {
            counts[shared] = std::popcount(shared);
            compatible[shared] = std::none_of(core.begin(), core.end(), [shared](Mask x) {
                return std::popcount(shared & x) >= 4;
            });
        }
        std::vector<Mask> seed;
        for (Mask m = 0; m <= full; ++m) {
            if (std::popcount(m) < 4) continue;
            bool good = true;
            for (int i = 0; i < width && good; ++i)
                for (int j = 0; j < i; ++j)
                    if (std::popcount(m & core[i] & core[j]) >= 4) {
                        good = false;
                        break;
                    }
            if (good) seed.push_back(m);
        }
        visit(0, seed);
    }
};
}

int main(int argc, char** argv) {
    bool firstOnly = argc == 2 && std::string(argv[1]) == "--first";
    if (argc != 1 && !firstOnly) throw std::runtime_error("usage: z18_regular_wing [--first]");
    std::array<Mask, width> rows{};
    int id = 0;
    while (std::cin >> rows[0]) {
        for (int i = 1; i < width; ++i)
            if (!(std::cin >> rows[i])) throw std::runtime_error("incomplete corner");
        Search search;
        search.firstOnly = firstOnly;
        search.run(rows);
        std::cout << id++ << '\t' << search.nodes << '\t' << search.solutions;
        if (firstOnly && search.solutions)
            for (Mask mask : search.added) std::cout << '\t' << mask;
        std::cout << std::endl;
    }
}
