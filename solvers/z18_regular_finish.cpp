// Complete the bottom seven rows of an anchored square with one
// strip fixed. Enumerate all legal bottom-row supports first.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = unsigned;
constexpr int top = 11, width = 17, needed = 7;

struct Search {
    std::array<Mask, 18> rows{};
    std::array<int, width> deficit{};
    std::array<std::vector<Mask>, needed + 1> candidates;
    std::uint64_t visits = 0;
    std::array<unsigned char, 1u << width> pairCache{};
    std::vector<Mask> topPairs;

    bool compatibleWithTop(Mask shared) {
        auto& value = pairCache[shared];
        if (!value) {
            value = 1;
            for (Mask m : topPairs) if (std::popcount(m & shared) >= 4) {
                value = 2;
                break;
            }
        }
        return value == 1;
    }

    bool legal(Mask row, int depth, int limit = 4) const {
        for (int i = 0; i < depth; ++i) {
            Mask a = row & rows[i];
            if (std::popcount(a) < limit) continue;
            for (int j = 0; j < i; ++j) {
                Mask b = a & rows[j];
                if (std::popcount(b) < limit) continue;
                for (int k = 0; k < j; ++k)
                    if (std::popcount(b & rows[k]) >= limit) return false;
            }
        }
        return true;
    }

    bool visit(int depth, bool shortLast = false) {
        ++visits;
        int left = needed - depth;
        Mask required = 0, available = 0, extra = 0;
        if (shortLast && left == 1) {
            for (int i = 0; i < width; ++i) {
                if (deficit[i] < 0 || deficit[i] > 2) return false;
                if (deficit[i] == 2) extra |= 1u << i;
                if (deficit[i]) available |= 1u << i;
            }
            if (std::popcount(extra) > 1) return false;
            if (extra) {
                if (std::popcount(available) != 10 || !legal(available, top + depth)) return false;
                rows[top + depth] = available;
                return true;
            }
            if (std::popcount(available) != 11) return false;
            for (Mask m = available; m; m &= m-1) {
                Mask candidate = available ^ (m & -m);
                if (legal(candidate, top + depth)) {
                    rows[top + depth] = candidate;
                    return true;
                }
            }
            return false;
        }
        for (int i = 0; i < width; ++i) {
            if (deficit[i] < 0 || deficit[i] > left + int(shortLast)) return false;
            if (deficit[i] > left) extra |= 1u << i;
            if (deficit[i] >= left) required |= 1u << i;
            if (deficit[i] > 0) available |= 1u << i;
        }
        if (!left) return true;
        if (std::popcount(extra) > 1) return false;
        auto& list = candidates[depth];
        auto& next = candidates[depth + 1];
        Mask mustAppear = 0, forbidden = 0;
        for (int i = 0; i < width; ++i) {
            if (deficit[i]) mustAppear |= 1u << i;
            else forbidden |= 1u << i;
        }
        Mask possible = 0, common = (1u << width) - 1;
        for (Mask m : list) {
            possible |= m;
            common &= m;
        }
        if (!shortLast && (possible & mustAppear) != mustAppear) return false;
        if (common & forbidden) return false;
        for (std::size_t j = 0; j < list.size(); ++j) {
            Mask m = list[j];
            int misses = std::popcount(required & ~m);
            if (misses > int(shortLast && !extra) || (m & available) != m) continue;
            if (!legal(m, top + depth)) continue;
            rows[top + depth] = m;
            for (Mask r = m; r; r &= r-1) --deficit[std::countr_zero(r)];
            next.clear();
            if (left > 1) {
                // Two bottom rows and any two top/previous rows
                // cannot share four columns.
                for (std::size_t k = j; k < list.size(); ++k) {
                    Mask t = list[k], shared = t & m;
                    bool compatible = compatibleWithTop(shared);
                    for (int i = top; i < top+depth && compatible; ++i) {
                        Mask a = shared & rows[i];
                        if (std::popcount(a) < 4) continue;
                        for (int q = 0; q < i; ++q)
                            if (std::popcount(a & rows[q]) >= 4) {
                                compatible = false;
                                break;
                            }
                    }
                    if (compatible) next.push_back(t);
                }
            }
            if ((left == 1 || !next.empty()) && visit(depth + 1, shortLast)) return true;
            for (Mask r = m; r; r &= r-1) ++deficit[std::countr_zero(r)];
        }
        return false;
    }

    bool run(const std::array<Mask, 10>& corner, const std::array<Mask, 7>& strip, int defectMode) {
        rows[0] = (1u << 10) - 1;
        for (int i = 0; i < 10; ++i) rows[i+1] = corner[i];
        for (int j = 0; j < 7; ++j)
            for (int i = 0; i < 10; ++i)
                if ((strip[j] >> i) & 1) rows[i+1] |= 1u << (10+j);
        for (int i = 1; i < top; ++i)
            if (std::popcount(rows[i]) != 10 || !legal(rows[i], i, 3)) return false;
        int overflow = 0;
        for (int j = 0; j < width; ++j) {
            deficit[j] = 11;
            for (int i = 0; i < top; ++i) deficit[j] -= (rows[i] >> j) & 1;
            if (deficit[j] < 0 || deficit[j] > needed + int(defectMode != 0)) return false;
            overflow += deficit[j] > needed;
        }

        if (overflow > 1) return false;
        for (int i = 0; i < top; ++i)
            for (int j = 0; j < i; ++j) {
                Mask shared = rows[i] & rows[j];
                if (std::popcount(shared) >= 4) topPairs.push_back(shared);
            }
        std::vector<Mask> forbidden;
        for (int i = 0; i < top; ++i)
            for (int j = 0; j < i; ++j)
                for (int k = 0; k < j; ++k) {
                    Mask shared = rows[i] & rows[j] & rows[k];
                    if (std::popcount(shared) >= 4) forbidden.push_back(shared);
                }
        auto makeCandidates = [&](int degree) {
            std::vector<Mask> result;
            for (Mask m = (1u << degree) - 1; m < 1u << width;) {
                if (std::none_of(forbidden.begin(), forbidden.end(), [m](Mask x) {
                    return std::popcount(m & x) >= 4;
                })) result.push_back(m);
                Mask low = m & -m, carry = m + low;
                m = carry | (((carry ^ m) >> 2) / low);
            }
            return result;
        };
        candidates[0] = makeCandidates(11);
        if (!defectMode) return visit(0);
        if (defectMode == 2) return visit(0, true);

        // The unique bottom row of size ten can be placed first.
        // Try each non-anchor column as the degree-ten column.
        auto shortRows = makeCandidates(10);
        for (int col = 0; col < width; ++col) {
            if (!deficit[col]) continue;
            --deficit[col];
            for (Mask m : shortRows) {
                rows[top] = m;
                for (Mask r = m; r; r &= r-1) --deficit[std::countr_zero(r)];
                candidates[1] = candidates[0];
                if (visit(1)) return true;
                for (Mask r = m; r; r &= r-1) ++deficit[std::countr_zero(r)];
            }
            ++deficit[col];
        }
        return false;
    }
};
}

int main(int argc, char** argv) {
    int defectMode = 0;
    if (argc == 2 && std::string(argv[1]) == "--197") defectMode = 1;
    if (argc == 2 && std::string(argv[1]) == "--197-last") defectMode = 2;
    if (argc != 1 && !defectMode)
        throw std::runtime_error("usage: z18_regular_finish [--197|--197-last]");
    std::array<Mask, 10> corner;
    int id = 0;
    while (std::cin >> corner[0]) {
        for (int i = 1; i < 10; ++i)
            if (!(std::cin >> corner[i]) || corner[i] >= 1024)
                throw std::runtime_error("invalid corner");
        if (corner[0] >= 1024) throw std::runtime_error("invalid corner");
        std::array<Mask, 7> strip;
        for (Mask& m : strip)
            if (!(std::cin >> m) || m >= 1024) throw std::runtime_error("invalid strip");
        Search search;
        bool found = search.run(corner, strip, defectMode);
        std::cerr << id++ << '\t' << search.candidates[0].size() << '\t'
                  << search.visits << '\t' << found << std::endl;
        if (found) {
            for (int i = 0; i < 18; ++i) {
                std::cout << int(i < top);
                for (int j = 0; j < width; ++j) std::cout << ((search.rows[i] >> j) & 1);
                std::cout << '\n';
            }
            return 0;
        }
    }
}
