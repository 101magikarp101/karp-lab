// Independent regular completion check using capacity counters for
// column quadruples and a least-frequency unsatisfied column.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Mask = unsigned;
constexpr int width = 17, limit = 1 << width;
std::array<int, limit> id{};
std::vector<int> subsets[limit];
constexpr int quadCount = 2380, rowCount = 12376, words = (rowCount + 63) / 64;
using Candidates = std::array<std::uint64_t, words>;
std::array<Candidates, quadCount> omitQuad{};
std::array<Mask, quadCount> quadMasks{};
std::array<Mask, rowCount> fullRows{};


void prepare() {
    int used = 0;
    for (Mask q = 0; q < limit; ++q)
        if (std::popcount(q) == 4) {
            id[q] = used;
            quadMasks[used++] = q;
        }
    int row = 0;
    for (Mask m = 0; m < limit; ++m) {
        if (std::popcount(m) < 10 || std::popcount(m) > 11) continue;
        for (Mask a = m; a; a &= a-1)
            for (Mask b = a & (a-1); b; b &= b-1)
                for (Mask c = b & (b-1); c; c &= c-1)
                    for (Mask d = c & (c-1); d; d &= d-1)
                        subsets[m].push_back(id[(a&-a) | (b&-b) | (c&-c) | (d&-d)]);
        if (std::popcount(m) == 11) {
            fullRows[row] = m;
            for (int q : subsets[m]) omitQuad[q][row / 64] |= std::uint64_t(1) << (row % 64);
            ++row;
        }
    }
    if (row != rowCount || used != quadCount) throw std::logic_error("invalid mask counts");
    for (auto& mask : omitQuad)
        for (auto& word : mask) word = ~word;
}

struct Check {
    std::array<int, width> needed{};
    std::array<unsigned char, quadCount> loads{};
    std::vector<Mask> buffers[8];
    std::vector<Mask> saturated[8];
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
            if ((row & required) != required || (row & banned)) continue;
            // The parent already removed rows containing any earlier
            // saturated quadruple. Only the latest ones can matter.
            bool legal = true;
            for (Mask quad : saturated[left]) {
                if ((row & quad) == quad) {
                    legal = false;
                    break;
                }
            }
            if (!legal) continue;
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
            auto& newlySaturated = saturated[left-1];
            newlySaturated.clear();
            for (int i : subsets[row])
                if (++loads[i] == 3) newlySaturated.push_back(quadMasks[i]);
            for (Mask m = row; m; m &= m-1) --needed[std::countr_zero(m)];
            if (search(left-1)) return true;
            for (Mask m = row; m; m &= m-1) ++needed[std::countr_zero(m)];
            for (int i : subsets[row]) --loads[i];
        }
        return false;
    }

    template<std::size_t Words, std::size_t Rows>
    std::vector<Mask> initialCandidates(
        const std::array<std::array<std::uint64_t, Words>,quadCount>& omit,
        const std::array<Mask,Rows>& rowMasks) const {
        std::array<std::uint64_t, Words> candidates;
        candidates.fill(~std::uint64_t(0));
        candidates.back() >>= Words * 64 - Rows;
        for (int q = 0; q < quadCount; ++q)
            if (loads[q] == 3)
                for (std::size_t w = 0; w < Words; ++w) candidates[w] &= omit[q][w];
        std::vector<Mask> result;
        for (std::size_t w = 0; w < Words; ++w)
            for (auto bits = candidates[w]; bits; bits &= bits - 1)
                result.push_back(rowMasks[w * 64 + std::countr_zero(bits)]);
        return result;
    }

    bool completeWithDefects(int left) {
        ++nodes;
        Mask required = 0, banned = 0, overflow = 0;
        for (int j = 0; j < width; ++j) {
            if (needed[j] < 0 || needed[j] > left + 1) return false;
            if (needed[j] >= left) required |= 1u << j;
            if (needed[j] == 0) banned |= 1u << j;
            if (needed[j] > left) overflow |= 1u << j;
        }
        if (std::popcount(overflow) > 1) return false;
        if (left == 1) {
            Mask row = (limit - 1) ^ banned;
            if (overflow) return std::popcount(row) == 10 && canAdd(row);
            if (std::popcount(row) != 11) return false;
            for (Mask m = row; m; m &= m-1)
                if (canAdd(row ^ (m & -m))) return true;
            return false;
        }
        auto& live = buffers[left-1];
        live.clear();
        std::array<int,width> frequencies{};
        for (Mask row : buffers[left]) {
            if ((row & banned) || std::popcount(required & ~row) > int(overflow == 0)) continue;
            bool legal = true;
            for (Mask quad : saturated[left])
                if ((row & quad) == quad) {
                    legal = false;
                    break;
                }
            if (!legal) continue;
            live.push_back(row);
            for (Mask m = row; m; m &= m-1) ++frequencies[std::countr_zero(m)];
        }
        // A deficit of at least three requires a full row, even if
        // both the short row and the short column affect it.
        int pivot = -1;
        for (int j = 0; j < width; ++j) if (needed[j] >= 3) {
            if (!frequencies[j]) return false;
            if (pivot == -1 || frequencies[j] < frequencies[pivot]) pivot = j;
        }
        for (Mask row : live) {
            if (pivot >= 0 && !(row >> pivot & 1)) continue;
            saturated[left-1].clear();
            for (int q : subsets[row])
                if (++loads[q] == 3) saturated[left-1].push_back(quadMasks[q]);
            for (Mask m = row; m; m &= m-1) --needed[std::countr_zero(m)];
            if (completeWithDefects(left-1)) return true;
            for (Mask m = row; m; m &= m-1) ++needed[std::countr_zero(m)];
            for (int q : subsets[row]) --loads[q];
        }
        return false;
    }

    bool run(const std::array<Mask, 10>& corner, const std::array<Mask, 7>& wing, bool nearRegular) {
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
        buffers[7] = initialCandidates(omitQuad, fullRows);
        return nearRegular ? completeWithDefects(7) : search(7);
    }
};

template<std::size_t N>
void rest(std::array<Mask, N>& masks, std::size_t first) {
    for (std::size_t i = first; i < N; ++i)
        if (!(std::cin >> masks[i]) || masks[i] >= 1024) throw std::runtime_error("invalid mask");
}
}

int main(int argc, char** argv) {
    bool nearRegular = argc == 2 && std::string_view(argv[1]) == "--197";
    if (argc != 1 && !nearRegular) throw std::invalid_argument("usage: check_z18_regular_finish [--197]");
    prepare();
    int i = 0;
    std::array<Mask, 10> corner;
    while (std::cin >> corner[0]) {
        if (corner[0] >= 1024) throw std::runtime_error("invalid corner");
        rest(corner, 1);
        std::array<Mask, 7> wing;
        rest(wing, 0);
        Check c;
        bool found = c.run(corner, wing, nearRegular);
        std::cout << i++ << '\t' << c.nodes << '\t' << found << std::endl;
        if (found) return 1;
    }
}
