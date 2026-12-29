// Complete an anchored neighbourhood by packing outside columns into four-row capacities.
#ifndef CORE_WIDTH
#define CORE_WIDTH 10
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = unsigned;
using Bits = std::uint64_t;
constexpr int rows = 18, old_width = CORE_WIDTH, outside = rows - old_width, target = 197;
static_assert(old_width >= 10 && old_width <= 12);
constexpr int next_load_cap = old_width == 10 ? 110 : old_width == 11 ? 119 : 128;
constexpr Mask anchor = 1u << 17, limit = 1u << rows;
constexpr int quad_count = 3060;
using Pool = std::vector<Bits>;
using Old = std::array<Mask, old_width>;
using Core = std::array<Mask, rows - 1>;
std::array<std::uint16_t, limit> quad_id;
std::array<Mask, quad_count> quads;

void prepare() {
    unsigned n = 0;
    for (Mask m = 0; m < limit; ++m)
        if (std::popcount(m) == 4) {
            quad_id[m] = n;
            quads[n++] = m;
        }
    if (n != quads.size()) throw std::logic_error("incorrect quadruple count");
}

template<int N>
std::vector<Mask> intersections(const Old& cols) {
    std::vector<Mask> result;
    for (int i = 0; i < old_width; ++i)
        for (int j = 0; j < i; ++j) {
            Mask common = cols[i] & cols[j];
            if constexpr (N == 2) {
                if (std::popcount(common) >= 4) result.push_back(common);
            } else {
                for (int k = 0; k < j; ++k)
                    if (Mask m = common & cols[k]; std::popcount(m) >= 4)
                        result.push_back(m);
            }
        }
    std::sort(result.begin(), result.end());
    result.erase(std::unique(result.begin(), result.end()), result.end());
    std::stable_sort(result.begin(), result.end(), [](Mask a, Mask b) {
        return std::popcount(a) > std::popcount(b);
    });
    return result;
}

bool compatible(Mask m, const std::vector<Mask>& forbidden) {
    for (Mask q : forbidden)
        if (std::popcount(m & q) >= 4) return false;
    return true;
}

int gain(Mask m) { return std::popcount(m) - 10; }

struct ExcessBound {
    const std::vector<Mask>& pairs;
    int best = 0;
    std::uint64_t nodes = 0;
    bool stopped = false;

    void improve(const std::vector<Mask>& live, int selected, int left) {
        best = std::max(best, selected);
        if (left == 0 || stopped) return;
        if (++nodes > 100000) {
            stopped = true;
            return;
        }
        for (std::size_t i = 0; i < live.size(); ++i) {
            int value = gain(live[i]);
            if (selected + left * value <= best) return;
            std::vector<Mask> next;
            for (std::size_t j = i; j < live.size(); ++j)
                if (compatible(live[i] & live[j], pairs)) next.push_back(live[j]);
            improve(next, selected + value, left - 1);
        }
    }
};

struct Completion {
    std::array<Mask, outside> selected{};
    std::array<unsigned char, quad_count> remaining{};
    std::vector<Mask> supports;
    std::vector<std::vector<std::uint16_t>> incidence;
    std::vector<Pool> excludes;
    std::uint64_t nodes = 0, node_limit;
    int required_excess = 0, excess_upper = 0;
    bool interrupted = false;

    explicit Completion(std::uint64_t bound) : node_limit(bound) {}

    bool walk(int left, int needed, std::size_t first, const Pool& available) {
        if (++nodes > node_limit) {
            interrupted = true;
            return false;
        }
        if (left == 0) return needed == 0;
        int low = (needed + left - 1) / left;
        for (std::size_t w = first / 64; w < available.size(); ++w) {
            Bits bits = available[w];
            if (w == first / 64) bits &= ~Bits(0) << (first % 64);
            for (; bits; bits &= bits - 1) {
                std::size_t i = w * 64 + std::countr_zero(bits);
                Mask m = supports[i];
                int weight = std::popcount(m);
                if (weight < low || interrupted) return false;
                if (weight > needed) continue;
                selected[outside - left] = m;
                Pool next = available;
                for (auto q : incidence[i]) if (--remaining[q] == 0)
                    for (std::size_t p = 0; p < next.size(); ++p) next[p] &= excludes[q][p];
                if (walk(left - 1, needed - weight, i, next)) return true;
                for (auto q : incidence[i]) ++remaining[q];
            }
        }
        return false;
    }

    bool run(const Old& old, int load) {
        for (int q = 0; q < quad_count; ++q) {
            int used = 0;
            for (Mask column : old) used += (column & quads[q]) == quads[q];
            if (used > 3) throw std::invalid_argument("forbidden rectangle in fixed columns");
            remaining[q] = 3 - used;
        }
        const int needed = target - old_width - load;
        required_excess = needed - 10 * outside;
        const auto pairs = intersections<2>(old);
        // A fourth row covering an old column triple would form a K44.
        // Generate subsets by highest bit, preserving ascending mask order
        // within each size. Split off the anchor to enforce its load cap.
        using Triples = std::bitset<old_width*(old_width-1)*(old_width-2)/6>;
        std::array<Triples,rows> covered{};
        int id = 0;
        for (Mask t : intersections<3>(old)) {
            for (Mask bits=t; bits; bits &= bits-1)
                covered[std::countr_zero(bits)].set(id);
            ++id;
        }
        std::array<std::vector<Mask>,rows+1> by_size;
        auto generate = [&](auto&& self, int i, Mask chosen, int n, int low, int high,
                            Triples one, Triples two, Triples three) -> void {
            if (n >= low) by_size[n].push_back(chosen);
            if (n >= high) return;
            for (int j=std::max(0,low-n-1); j<i; ++j) {
                const auto& t=covered[j];
                if ((three&t).none())
                    self(self,j,chosen|(1u<<j),n+1,low,high,one|t,two|(one&t),three|(two&t));
            }
        };
        generate(generate,17,0,0,11,17,{},{},{});
        std::vector<Mask> high;
        for(int d=17;d>10;--d)
            high.insert(high.end(),by_size[d].begin(),by_size[d].end());
        ExcessBound bound{pairs};
        bound.improve(high, 0, outside);
        excess_upper = bound.stopped && !high.empty() ? outside * gain(high.front()) : bound.best;
        if (excess_upper < required_excess) return false;

        // Any shortfall below ten must be paid for by positive excess.
        const int least = std::max(0, 10 + required_excess - excess_upper);
        supports = high;
        generate(generate,17,0,0,least,10,{},{},{});
        int cap=std::min(10,next_load_cap+1-load);
        if (cap>=least && cap>=1)
            generate(generate,17,anchor,1,least,cap,covered[17],{},{});
        for (int d=10;d>=least;--d)
            supports.insert(supports.end(),by_size[d].begin(),by_size[d].end());

        if (supports.empty()) return false;
        std::size_t words = (supports.size() + 63) / 64;
        excludes.assign(quad_count, Pool(words, ~Bits(0)));
        incidence.resize(supports.size());
        for (std::size_t i = 0; i < supports.size(); ++i)
            for (Mask a = supports[i]; a; a &= a - 1)
                for (Mask b = a & (a - 1); b; b &= b - 1)
                    for (Mask c = b & (b - 1); c; c &= c - 1)
                        for (Mask d = c & (c - 1); d; d &= d - 1) {
                            auto id = quad_id[(a & -a) | (b & -b) | (c & -c) | (d & -d)];
                            incidence[i].push_back(id);
                            excludes[id][i / 64] &= ~(Bits(1) << (i % 64));
                        }
        Pool available(words, ~Bits(0));
        if (supports.size() % 64) available.back() >>= 64 - supports.size() % 64;
        return walk(outside, needed, 0, available);
    }
};

int main_impl(int argc, char** argv) {
    if (argc != 3) throw std::invalid_argument("usage: z18_complete_ten output max-nodes-per-core");
    auto max_nodes = std::stoull(argv[2]);
    if (!max_nodes) throw std::invalid_argument("use a positive node budget");
    prepare();
    Core rows_masks{};
    for (int case_index = 0; std::cin >> rows_masks[0]; ++case_index) {
        for (int i = 1; i < rows - 1; ++i)
            if (!(std::cin >> rows_masks[i])) throw std::invalid_argument("incomplete core");
        Old cols;
        cols.fill(anchor);
        int load = 0;
        for (int i = 0; i < rows - 1; ++i) {
            if (rows_masks[i] >= 1u << old_width) throw std::invalid_argument("row mask exceeds core width");
            load += std::popcount(rows_masks[i]);
            for (int j = 0; j < old_width; ++j)
                cols[j] |= ((rows_masks[i] >> j) & 1u) << i;
        }
        if (old_width == 10 ? (load != 103 && load != 104)
                            : load != (old_width == 11 ? 110 : 119))
            throw std::invalid_argument("unexpected load for this width");
        Completion search(max_nodes);
        bool found = search.run(cols, load);
        std::cout << case_index << '\t' << load << '\t' << search.excess_upper << '\t'
                  << search.supports.size() << '\t' << search.nodes << '\t'
                  << (found ? "sat" : search.interrupted ? "unknown" : "empty") << std::endl;
        if (found) {
            std::ofstream out(argv[1]);
            for (int r = 0; r < rows; ++r) {
                int i = (r + rows - 1) % rows;
                for (Mask m : cols) out << ((m >> i) & 1);
                for (Mask m : search.selected) out << ((m >> i) & 1);
                out << '\n';
            }
            if (!out) throw std::runtime_error("could not save witness");
            return 0;
        }
    }
    if (!std::cin.eof()) throw std::invalid_argument("invalid core input");
    return 0;
}
}

int main(int argc, char** argv) { return main_impl(argc, argv); }
