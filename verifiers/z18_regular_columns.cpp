// Independent strip enumeration by columns of prescribed sizes.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Mask = unsigned;
using Set = std::array<std::uint64_t,16>;
constexpr int width = 10, length = 7, limit = 1 << width;
Set bySize[11], contains[10], avoid[limit];
constexpr int quadCount = 210;
using QuadSet = std::array<std::uint64_t, 4>;
std::array<QuadSet, limit> quadruples{};
std::array<Set, quadCount> omitQuad{};

void insert(Set& set, Mask m) { set[m >> 6] |= std::uint64_t(1) << (m & 63); }
void intersect(Set& a, const Set& b) {
    for (int j = 0; j < 16; ++j) a[j] &= b[j];
}

using Sizes = std::array<int,length>;
const std::vector<Sizes>& profiles(int weight, bool nearRegular) {
    static std::map<std::pair<int, bool>,std::vector<Sizes>> tables;
    auto [it, fresh] = tables.try_emplace({weight, nearRegular});
    if (!fresh) return it->second;
    Sizes sizes;
    int minimum = nearRegular && weight > 56 ? 3 : 4;
    auto visit = [&](auto&& self, int depth, int cap, int sum, int spent) -> void {
        if (depth == length) {
            if (sum == 0) it->second.push_back(sizes);
            return;
        }
        if (sum > cap * (length-depth)) return;
        for (int d = minimum; d <= cap && d <= sum - minimum*(length-depth-1); ++d) {
            if (d == 3 && depth > 0 && sizes[depth-1] == 3) continue;
            int next = spent + (d-6)*(d-7);
            if (next > 11*weight-606) continue;
            sizes[depth] = d;
            self(self, depth+1, d, sum-d, next);
        }
    };
    visit(visit, 0, nearRegular ? 8 : width, 100-weight, 0);
    return it->second;
}

struct Search {
    std::array<int,width> deficit{}, slack{};
    std::array<Mask,width> core{};
    std::array<Mask,length> selected{};
    std::array<Set,limit> nextAllowed{};
    std::array<bool,limit> ready{};
    Sizes sizes;
    int targets[8]{};
    int weight = 0;
    int outputId = -1;
    bool nearRegular = false, capacities = false;
    std::array<QuadSet, length> seenOnce{};

    void forbidQuads(Set& candidates, const QuadSet& forbidden) const {
        for (int w = 0; w < int(forbidden.size()); ++w)
            for (auto bits = forbidden[w]; bits; bits &= bits-1)
                intersect(candidates, omitQuad[w * 64 + std::countr_zero(bits)]);
    }

    void addColumn(int depth, Mask m, Set& next) {
        QuadSet newSaturated;
        for (int j = 0; j < int(newSaturated.size()); ++j) {
            newSaturated[j] = quadruples[m][j] & seenOnce[depth][j];
            seenOnce[depth+1][j] = quadruples[m][j] | seenOnce[depth][j];
        }
        forbidQuads(next, newSaturated);
    }
    std::uint64_t nodes = 0, count = 0;

    const Set& compatible(Mask m) {
        if (!ready[m]) {
            ready[m] = true;
            auto& set = nextAllowed[m];
            set.fill(~std::uint64_t(0));
            for (Mask c : core)
                if (std::popcount(c & m) >= 4) intersect(set, avoid[c & m]);
        }
        return nextAllowed[m];
    }

    void visit(int depth, const Set& candidates) {
        ++nodes;
        int left = length-depth;
        if (!left) {
            ++count;
            if (outputId >= 0) {
                std::cout << outputId;
                for (Mask m : selected) std::cout << '\t' << m;
                std::cout << '\n';
            }
            return;
        }
        Set current = candidates;
        intersect(current, bySize[sizes[depth]]);
        int last = depth && sizes[depth] == sizes[depth-1] ? selected[depth-1] : 0;
        int cost = sizes[depth] - 1;
        for (int i = 0; i < width; ++i) {
            int n = deficit[i];
            if (n < 0 || n > left || slack[i] < targets[n]) return;
            if (n == left) intersect(current, contains[i]);
            if (n == 0 || slack[i] < cost + targets[n-1])
                for (int j = 0; j < 16; ++j) current[j] &= ~contains[i][j];
        }
        for (int i = last / 64; i < 16; ++i) {
            auto word = current[i];
            if (i == last / 64) word &= ~std::uint64_t(0) << (last & 63);
            for (; word; word &= word-1) {
                Mask m = i*64 + std::countr_zero(word);
                selected[depth] = m;
                for (Mask z=m; z; z&=z-1) {
                    int j = std::countr_zero(z);
                    --deficit[j];
                    slack[j] -= cost;
                }
                Set next = candidates;
                if (left > 1 && capacities) {
                    addColumn(depth, m, next);
                } else if (left > 1) {
                    intersect(next, compatible(m));
                    for (int j = 0; j < depth; ++j)
                        if (std::popcount(selected[j] & m) >= 4)
                            intersect(next, avoid[selected[j] & m]);
                }
                visit(depth + 1, next);
                for (Mask z=m; z; z&=z-1) {
                    int j = std::countr_zero(z);
                    ++deficit[j];
                    slack[j] += cost;
                }
            }
        }
    }

    void run(const std::array<Mask,width>& rows) {
        for (int i = 0; i < width; ++i) {
            if (rows[i] >= limit || std::popcount(rows[i]) < 3)
                throw std::runtime_error("invalid corner");
            int d = std::popcount(rows[i]);
            deficit[i] = width - d;
            weight += d;
            for (Mask z=rows[i]; z; z&=z-1) core[std::countr_zero(z)] |= 1u << i;
        }
        int budget = 11*weight - 606;
        for (Mask c : core) {
            int d = std::popcount(c);
            budget -= (d-5)*(d-6);
        }
        for (int i = 0; i < width; ++i) {
            slack[i] = weight;
            for (Mask z=rows[i]; z; z&=z-1)
                slack[i] -= std::popcount(core[std::countr_zero(z)]);
        }
        Set start;
        start.fill(~std::uint64_t(0));
        if (capacities) {
            QuadSet saturated{};
            for (Mask m : core)
                for (int j = 0; j < int(saturated.size()); ++j) {
                    saturated[j] |= seenOnce[0][j] & quadruples[m][j];
                    seenOnce[0][j] |= quadruples[m][j];
                }
            forbidQuads(start, saturated);
        } else {
            for (int i = 0; i < width; ++i)
                for (int j = 0; j < i; ++j)
                    if (std::popcount(core[i]&core[j]) >= 4)
                        intersect(start, avoid[core[i]&core[j]]);
        }
        for (const auto& p : profiles(weight, nearRegular)) {
            int penalty = 0;
            for (int d : p) penalty += (d-6)*(d-7);
            if (penalty > budget) continue;
            sizes = p;
            for (int i = 1; i <= length; ++i)
                targets[i] = targets[i-1] + p[length-i] - 1;
            visit(0, start);
        }
    }
};
}

int main(int argc, char** argv) {
    bool list = false, nearRegular = false, capacities = false;
    for (int i = 1; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--list") list = true;
        else if (arg == "--near-regular") nearRegular = true;
        else if (arg == "--capacities") capacities = true;
        else throw std::invalid_argument("usage: check_z18_regular_columns [--list] [--near-regular] [--capacities]");
    }
    if (capacities) {
        int q = 0;
        for (Mask subset = 0; subset < limit; ++subset) {
            if (std::popcount(subset) != 4) continue;
            for (Mask m = 0; m < limit; ++m) {
                if ((m & subset) == subset) quadruples[m][q / 64] |= std::uint64_t(1) << (q % 64);
                else insert(omitQuad[q], m);
            }
            ++q;
        }
        if (q != quadCount) throw std::logic_error("incorrect quadruple count");
    }
    for (Mask m = 0; m < limit; ++m) {
        insert(bySize[std::popcount(m)], m);
        for (Mask z=m; z; z&=z-1) insert(contains[std::countr_zero(z)], m);
        for (Mask shared = 0; shared < limit; ++shared)
            if (std::popcount(m & shared) < 4) insert(avoid[shared], m);
    }
    std::array<Mask,width> rows;
    int id = 0;
    while (std::cin >> rows[0]) {
        for (int i = 1; i < width; ++i)
            if (!(std::cin >> rows[i])) throw std::runtime_error("incomplete corner");
        Search search;
        search.nearRegular = nearRegular;
        search.capacities = capacities;
        if (list) search.outputId = id;
        search.run(rows);
        auto& receipts = list ? std::cerr : std::cout;
        receipts << id++ << '\t' << search.nodes << '\t' << search.count << std::endl;
    }
}
