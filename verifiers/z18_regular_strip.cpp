// Independent strip enumeration by rows, up to permutation of the
// seven strip columns. Input is ten corner row masks per line.
#include <algorithm>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <string>
#include <vector>

namespace {
using U = std::uint64_t;
using Set = std::array<U, 2>;
constexpr int length = 10, width = 7;
Set allowed[4][128], sizeMask[8], ordered[128];
Set site[7];
Set allowedPenalty[12][128][11];
void insert(Set& bits, unsigned m) { bits[m >> 6] |= U(1) << (m & 63); }
void meet(Set& a, const Set& b) {
    for (int i = 0; i < 2; ++i) a[i] &= b[i];
}

struct Search {
    std::array<unsigned, length> core{}, wing{};
    std::array<int, width> degrees{};
    std::array<int, length> edgeBase{}, overlapPenalty{};
    Set remaining[length+1][length]{};
    std::uint64_t nodes = 0, count = 0;
    int weight = 0, id = 0, anchorBudget = 0;
    int minDegree = 4, maxDegree = length;
    bool list = false, pairBudget = false, reorder = false, nearRegular = false;
    std::array<int,length> original{};
    std::array<unsigned,width> columnHistory{};
    std::array<std::array<unsigned short, 1024>, length+1> wingSizes{};
    bool lookahead = false;

    bool anchorFeasible(int depth) const {
        std::array<int, width> low;
        int remainder = 100 - weight;
        for (int j = 0; j < width; ++j) {
            low[j] = std::max(minDegree, degrees[j]);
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
                if (low[k] < std::min(maxDegree, degrees[k] + length - depth) &&
                    (j < 0 || low[k] < low[j])) j = k;
            if (j == -1) return false;
            ++low[j];
        }
        int penalty = 0;
        for (int d : low) penalty += (d-6) * (d-7);
        return penalty <= anchorBudget;
    }

    void prepareWingSizes() {
        std::array<unsigned,length> columns{};
        for (int i = 0; i < length; ++i)
            for (unsigned m = core[i]; m; m &= m-1)
                columns[std::countr_zero(m)] |= 1u << i;
        std::vector<unsigned> common;
        for (int i = 0; i < length; ++i)
            for (int j = 0; j < i; ++j)
                if (std::popcount(columns[i] & columns[j]) >= 4)
                    common.push_back(columns[i] & columns[j]);
        for (unsigned m = 0; m < 1024; ++m) {
            int size = std::popcount(m);
            if (size < minDegree || size > maxDegree) continue;
            if (std::any_of(common.begin(), common.end(),
                            [&](unsigned x) { return std::popcount(m & x) >= 4; })) continue;
            for (int d = 0; d <= length; ++d)
                wingSizes[d][m & ((1u << d) - 1)] |= 1u << size;
        }
    }

    void visit(int depth, unsigned ties) {
        ++nodes;
        if (weight <= 56 && depth >= 6 && !anchorFeasible(depth)) return;
        if (depth == length) {
            if (nearRegular && std::count(degrees.begin(), degrees.end(), 3) > 1) return;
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
                    for (int i = 0; i < length; ++i) col |= ((wing[i] >> j) & 1) << original[i];
                    std::cout << '\t' << col;
                }
                std::cout << '\n';
            }
            return;
        }
        unsigned forced = 0, full = 0;
        int maximumTotal = 0, minimumTotal = 0;
        for (int j = 0; j < width; ++j) {
            int reach = degrees[j] + length - depth;
            int lower = minDegree, upper = maxDegree;
            if (reach < lower || degrees[j] > upper) return;
            if (reach == lower) forced |= 1u << j;
            if (degrees[j] == upper) full |= 1u << j;
            if (lookahead) {
                unsigned prefix = columnHistory[j];
                unsigned maximums = wingSizes[depth][prefix];
                if (!maximums) return;
                maximumTotal += std::bit_width(maximums) - 1;
                minimumTotal += std::countr_zero(maximums);
                if (!wingSizes[depth+1][prefix]) forced |= 1u << j;
                if (!wingSizes[depth+1][prefix | (1u << depth)]) full |= 1u << j;
            }
        }
        if (lookahead && (maximumTotal < 100 - weight || minimumTotal > 100 - weight)) return;
        Set choices = remaining[depth][depth];
        meet(choices, ordered[ties]);
        for (unsigned m = forced; m; m &= m-1)
            meet(choices, site[std::countr_zero(m)]);

        for (int block = 0; block < 2; ++block)
            for (U bits = choices[block]; bits; bits &= bits-1) {
                unsigned mask = block * 64 + std::countr_zero(bits);
                if (mask & full) continue;
                int addedPenalty[length], thisRow = overlapPenalty[depth];
                bool admissible = true;
                if (pairBudget) {
                    for (int j = 0; j < depth; ++j) {
                        // Both rows also meet the anchor column.
                        int shared = 1 + std::popcount(core[depth] & core[j])
                                       + std::popcount(mask & wing[j]);
                        int cost = (shared - 6) * (shared - 7);
                        if (overlapPenalty[j] + cost > 11*weight - 606) {
                            admissible = false;
                            break;
                        }
                        addedPenalty[j] = cost;
                        thisRow += cost;
                    }
                    if (!admissible || thisRow > 11*weight - 606) continue;
                }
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
                    if (pairBudget && weight == 56) {
                        int bound = 10 - std::max(thisRow, overlapPenalty[i]);
                        int shared = 1 + std::popcount(overlap);
                        meet(next, allowedPenalty[shared][mask][bound]);
                    }
                    viable = next[0] || next[1];
                }
                if (!viable) continue;
                for (unsigned m = mask; m; m &= m-1) {
                    int j = std::countr_zero(m);
                    ++degrees[j];
                    if (lookahead) columnHistory[j] |= 1u << depth;
                }
                int old = overlapPenalty[depth];
                if (pairBudget) {
                    overlapPenalty[depth] = thisRow;
                    for (int j = 0; j < depth; ++j) overlapPenalty[j] += addedPenalty[j];
                }
                visit(depth+1, ties & ~(mask ^ (mask << 1)));
                if (pairBudget) {
                    overlapPenalty[depth] = old;
                    for (int j = 0; j < depth; ++j) overlapPenalty[j] -= addedPenalty[j];
                }
                for (unsigned m = mask; m; m &= m-1) {
                    int j = std::countr_zero(m);
                    --degrees[j];
                    if (lookahead) columnHistory[j] ^= 1u << depth;
                }
            }
    }

    void orderRows() {
        auto old = core;
        unsigned chosen = 0;
        for (int depth = 0; depth < length; ++depth) {
            int best = -1;
            std::tuple<int,int,int,int> bestScore{};
            for (int i = 0; i < length; ++i) {
                if (chosen >> i & 1) continue;
                int quartets = 0, triples = 0, pairs = 0;
                for (int j = 0; j < depth; ++j) {
                    unsigned two = old[i] & core[j];
                    pairs += std::popcount(two);
                    for (int k = 0; k < j; ++k) {
                        unsigned three = two & core[k];
                        triples += std::popcount(three);
                        for (int l = 0; l < k; ++l)
                            quartets += std::popcount(three & core[l]);
                    }
                }
                auto score = std::tuple{quartets, triples, pairs, std::popcount(old[i])};
                if (best < 0 || score > bestScore) {
                    best = i;
                    bestScore = score;
                }
            }
            original[depth] = best;
            core[depth] = old[best];
            chosen |= 1u << best;
        }
    }

    void run() {
        if (reorder) orderRows();
        else for (int i = 0; i < length; ++i) original[i] = i;
        int columnCounts[length]{};
        for (unsigned row : core) {
            if (row >= 1024 || std::popcount(row) < 3)
                throw std::runtime_error("bad corner");
            weight += std::popcount(row);
            for (unsigned m = row; m; m &= m-1) ++columnCounts[std::countr_zero(m)];
        }
        anchorBudget = 11*weight - 606;
        for (int d : columnCounts) anchorBudget -= (d-5) * (d-6);
        if (anchorBudget < 0) return;
        if (nearRegular) {
            if (weight > 56) minDegree = 3;
            maxDegree = 8;
        }
        if (weight <= 56) {
            while ((minDegree-6)*(minDegree-7) > anchorBudget) ++minDegree;
            while ((maxDegree-6)*(maxDegree-7) > anchorBudget) --maxDegree;
        }
        for (int i = 0; i < length; ++i) {
            int degree = std::popcount(core[i]);
            remaining[0][i] = sizeMask[length - degree];
            // The corner row and anchor row share degree + 1 marks.
            overlapPenalty[i] = (degree - 5) * (degree - 6);
            for (unsigned m = core[i]; m; m &= m-1) edgeBase[i] += columnCounts[std::countr_zero(m)];
        }
        if (lookahead) prepareWingSizes();
        visit(0, 126);
    }
};
}

int main(int argc, char** argv) {
    bool list = false, pairBudget = false, reorder = false, nearRegular = false, lookahead = false;
    for (int i = 1; i < argc; ++i) {
        std::string option = argv[i];
        if (option == "--list") list = true;
        else if (option == "--pair-budget") pairBudget = true;
        else if (option == "--reorder") reorder = true;
        else if (option == "--near-regular") nearRegular = true;
        else if (option == "--lookahead") lookahead = true;
        else throw std::runtime_error("usage: check_z18_regular_strip [--list] [--pair-budget] [--reorder] [--near-regular] [--lookahead]");
    }
    if (pairBudget && nearRegular) throw std::invalid_argument("incompatible anchor assumptions");
    for (unsigned m = 0; m < 128; ++m) {
        insert(sizeMask[std::popcount(m)], m);
        for (int i = 0; i < 7; ++i) if (m >> i & 1) insert(site[i], m);
        for (unsigned q = 0; q < 128; ++q) {
            if (!(q & m & ~(m << 1))) insert(ordered[q], m);
            if (pairBudget) for (int common = 1; common < 12; ++common) {
                int shared = common + std::popcount(q & m);
                int penalty = (shared - 6) * (shared - 7);
                for (int c = penalty; c <= 10; ++c)
                    insert(allowedPenalty[common][q][c], m);
            }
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
        search.pairBudget = pairBudget;
        search.reorder = reorder;
        search.nearRegular = nearRegular;
        search.lookahead = lookahead;
        search.run();
        (list ? std::cerr : std::cout) << id++ << '\t' << search.nodes << '\t' << search.count << std::endl;
    }
}
