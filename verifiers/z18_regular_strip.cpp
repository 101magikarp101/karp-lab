// Independent strip enumeration by rows, up to permutation of the
// seven strip columns. Input is ten corner row masks per line.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using U = std::uint64_t;
using Set = std::array<U, 2>;
constexpr int length = 10, width = 7;
Set allowed[4][128], sizeMask[8], ordered[128];
Set site[7];
void insert(Set& bits, unsigned m) { bits[m >> 6] |= U(1) << (m & 63); }
void meet(Set& a, const Set& b) {
    for (int i = 0; i < 2; ++i) a[i] &= b[i];
}

struct Search {
    std::array<unsigned, length> core{}, wing{};
    std::array<int, width> degrees{};
    std::array<int, length> edgeBase{};
    Set remaining[length+1][length]{};
    std::uint64_t nodes = 0, count = 0;
    int weight = 0, id = 0, anchorBudget = 0;
    bool list = false;

    bool anchorFeasible(int depth) const {
        std::array<int, width> low;
        int remainder = 100 - weight;
        for (int j = 0; j < width; ++j) {
            low[j] = std::max(4, degrees[j]);
            remainder -= low[j];
        }
        if (remainder < 0) return false;
        for (int i = 0; i < depth; ++i) {
            int load = edgeBase[i];
            for (unsigned m = wing[i]; m; m &= m-1)
                load += low[std::countr_zero(m)] - 1;
            if (load > weight) return false;
        }
        // Convexity: the least sum is obtained by repeatedly adding
        // a mark to a smallest available column degree.
        while (remainder--) {
            int j = -1;
            for (int k = 0; k < width; ++k)
                if (low[k] < degrees[k] + length - depth && (j < 0 || low[k] < low[j])) j = k;
            if (j == -1) return false;
            ++low[j];
        }
        int penalty = 0;
        for (int d : low) penalty += (d-6) * (d-7);
        return penalty <= anchorBudget;
    }

    void visit(int depth, unsigned ties) {
        ++nodes;
        if (weight <= 56 && depth >= 6 && !anchorFeasible(depth)) return;
        if (depth == length) {
            for (int i = 0; i < length; ++i) {
                int edgeWeight = edgeBase[i];
                for (unsigned m = wing[i]; m; m &= m-1)
                    edgeWeight += degrees[std::countr_zero(m)] - 1;
                if (edgeWeight > weight) return;
            }
            ++count;
            if (list) {
                std::cout << id;
                for (int j = 0; j < width; ++j) {
                    unsigned col = 0;
                    for (int i = 0; i < length; ++i) col |= ((wing[i] >> j) & 1) << i;
                    std::cout << '\t' << col;
                }
                std::cout << '\n';
            }
            return;
        }
        unsigned forced = 0;
        for (int j = 0; j < width; ++j) {
            int reach = degrees[j] + length - depth;
            if (reach < 4) return;
            if (reach == 4) forced |= 1u << j;
        }
        Set choices = remaining[depth][depth];
        meet(choices, ordered[ties]);
        for (unsigned m = forced; m; m &= m-1)
            meet(choices, site[std::countr_zero(m)]);

        for (int block = 0; block < 2; ++block)
            for (U bits = choices[block]; bits; bits &= bits-1) {
                unsigned mask = block * 64 + std::countr_zero(bits);
                wing[depth] = mask;
                bool viable = true;
                for (int i = depth+1; i < length && viable; ++i) {
                    auto& next = remaining[depth+1][i];
                    next = remaining[depth][i];
                    unsigned overlap = core[depth] & core[i];
                    for (int j = 0; j < depth; ++j) {
                        unsigned three = overlap & core[j];
                        for (int k = 0; k < j; ++k) {
                            int budget = 3 - std::popcount(three & core[k]);
                            if (budget < 1 || budget > 3)
                                throw std::runtime_error("not a K3,3-free corner");
                            meet(next, allowed[budget][mask & wing[j] & wing[k]]);
                        }
                    }
                    viable = next[0] || next[1];
                }
                if (!viable) continue;
                for (unsigned m = mask; m; m &= m-1) ++degrees[std::countr_zero(m)];
                visit(depth+1, ties & ~(mask ^ (mask << 1)));
                for (unsigned m = mask; m; m &= m-1) --degrees[std::countr_zero(m)];
            }
    }

    void run() {
        int columnCounts[length]{};
        for (unsigned row : core) {
            if (row >= 1024 || std::popcount(row) < 3)
                throw std::runtime_error("bad corner");
            weight += std::popcount(row);
            for (unsigned m = row; m; m &= m-1) ++columnCounts[std::countr_zero(m)];
        }
        anchorBudget = 11*weight - 606;
        for (int d : columnCounts) anchorBudget -= (d-5) * (d-6);
        for (int i = 0; i < length; ++i) {
            remaining[0][i] = sizeMask[length - std::popcount(core[i])];
            for (unsigned m = core[i]; m; m &= m-1) edgeBase[i] += columnCounts[std::countr_zero(m)];
        }
        visit(0, 126);
    }
};
}

int main(int argc, char** argv) {
    bool list = argc == 2 && std::string(argv[1]) == "--list";
    if (argc != 1 && !list) throw std::runtime_error("usage: check_z18_regular_strip [--list]");
    for (unsigned m = 0; m < 128; ++m) {
        insert(sizeMask[std::popcount(m)], m);
        for (int i = 0; i < 7; ++i) if (m >> i & 1) insert(site[i], m);
        for (unsigned q = 0; q < 128; ++q) {
            if (!(q & m & ~(m << 1))) insert(ordered[q], m);
            for (int k = 1; k <= 3; ++k)
                if (std::popcount(q&m) < k) insert(allowed[k][q], m);
        }
    }

    int id = 0;
    while (true) {
        Search search;
        if (!(std::cin >> search.core[0])) break;
        for (int i = 1; i < length; ++i)
            if (!(std::cin >> search.core[i])) throw std::runtime_error("missing row");
        search.id = id;
        search.list = list;
        search.run();
        (list ? std::cerr : std::cout) << id++ << '\t' << search.nodes << '\t' << search.count << std::endl;
    }
}
