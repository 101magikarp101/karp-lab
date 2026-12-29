// Exact repair after erasing a set of rows of an 18-by-18 matrix.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = unsigned;
using Grid = std::array<Mask, 18>;
constexpr int order = 18;
constexpr Mask limit = 1u << order;

Grid read(const char* path) {
    std::ifstream file(path);
    Grid grid{};
    std::string line;
    for (Mask& row : grid) {
        if (!(file >> line) || line.size() != order || line.find_first_not_of("01") != std::string::npos)
            throw std::invalid_argument("expected an 18 by 18 binary matrix");
        for (int j = 0; j < order; ++j)
            row |= Mask(line[j] == '1') << j;
    }
    if (file >> line) throw std::invalid_argument("extra input after the matrix");
    return grid;
}

Grid transpose(const Grid& rows) {
    Grid columns{};
    for (int i = 0; i < order; ++i)
        for (Mask rest = rows[i]; rest; rest &= rest - 1)
            columns[std::countr_zero(rest)] |= 1u << i;
    return columns;
}

void save(const char* path, const Grid& grid) {
    std::ofstream out(path);
    if (!out) throw std::runtime_error("could not write witness");
    for (Mask row : grid) {
        for (int j = 0; j < order; ++j) out << ((row >> j) & 1);
        out << '\n';
    }
    if (!out) throw std::runtime_error("failed to write witness");
}

struct Quad {
    Mask columns;
    Mask rows;
};

struct Search {
    const Grid& grid;
    const int replaced;
    const int target;
    const bool other;
    std::vector<Quad> quads;
    std::vector<unsigned char> capacities = std::vector<unsigned char>(limit);
    std::vector<Mask> candidates;
    std::array<Mask, 7> selected{}, original{};
    std::uint64_t nodes = 0;

    Search(const Grid& input, int lines, int weight, bool different)
        : grid(input), replaced(lines), target(weight), other(different) {
        auto cols = transpose(grid);
        for (int d = 3; d < order; ++d)
            for (int c = 2; c < d; ++c)
                for (int b = 1; b < c; ++b)
                    for (int a = 0; a < b; ++a)
                        quads.push_back({(1u << a) | (1u << b) | (1u << c) | (1u << d),
                                         cols[a] & cols[b] & cols[c] & cols[d]});
    }

    bool pick(int depth, int start, int remaining) {
        ++nodes;
        if (depth == replaced) {
            if (remaining > 0) return false;
            if (!other) return true;
            auto sorted = selected;
            std::sort(sorted.begin(), sorted.begin() + replaced);
            return sorted != original;
        }
        int slots = replaced - depth;
        for (int i = start; i < int(candidates.size()); ++i) {
            Mask m = candidates[i];
            int degree = std::popcount(m);
            if (degree * slots < remaining) break;
            bool compatible = true;
            for (int j = 0; compatible && j < depth; ++j) {
                Mask pair = m & selected[j];
                compatible = !(capacities[pair] & 2);
                for (int k = 0; compatible && k < j; ++k) {
                    Mask triple = pair & selected[k];
                    compatible = !(capacities[triple] & 4);
                    for (int l = 0; compatible && l < k; ++l)
                        compatible = std::popcount(triple & selected[l]) < 4;
                }
            }
            if (!compatible) continue;
            selected[depth] = m;
            if (pick(depth + 1, i, remaining - degree)) return true;
        }
        return false;
    }

    bool repair(Mask erased) {
        if (other) {
            int i = 0;
            for (Mask bits = erased; bits; bits &= bits - 1)
                original[i++] = grid[std::countr_zero(bits)];
            std::sort(original.begin(), original.begin() + replaced);
        }
        Mask fixed = (limit - 1) ^ erased;
        int needed = target;
        for (Mask bits = fixed; bits; bits &= bits - 1) needed -= std::popcount(grid[std::countr_zero(bits)]);
        candidates.clear();
        std::fill(capacities.begin(), capacities.end(), 0);
        for (const auto& q : quads) {
            int load = std::popcount(fixed & q.rows);
            if (load > 3) return false;
            if (load) capacities[q.columns] = 8 - (1 << (3 - load));
        }
        for (Mask stride = 1; stride < limit; stride <<= 1)
            for (Mask base = 0; base < limit; base += 2 * stride)
                for (Mask i = base; i < base + stride; ++i)
                    capacities[i + stride] |= capacities[i];

        int minSize = std::max(0, needed - (replaced - 1) * order);
        for (Mask m = 0; m < limit; ++m)
            if (!(capacities[m] & 1) && std::popcount(m) >= minSize)
                candidates.push_back(m);
        std::sort(candidates.begin(), candidates.end(), [](Mask a, Mask b) {
            return std::popcount(a) > std::popcount(b);
        });
        return pick(0, 0, needed);
    }
};
}

int main(int argc, char** argv) {
    bool other = argc == 8 && std::string(argv[7]) == "--other";
    if (argc != 7 && !other)
        throw std::invalid_argument("usage: z18_replace_rows matrix lines target begin end output [--other]");
    Grid grid = read(argv[1]);
    int lines = std::stoi(argv[2]), target = std::stoi(argv[3]);
    int begin = std::stoi(argv[4]), end = std::stoi(argv[5]);
    if ((lines < 2 || lines > 7) || target < 1 || target > order * order || begin < 0 || begin >= end)
        throw std::invalid_argument("invalid search parameters");
    std::vector<Mask> groups;
    for (Mask m = 1; m < limit; ++m)
        if (std::popcount(m) == lines) groups.push_back(m);
    if (end > 2 * int(groups.size())) throw std::invalid_argument("invalid range");
    for (int orientation = 0; orientation < 2; ++orientation) {
        auto rows = orientation ? transpose(grid) : grid;
        Search search(rows, lines, target, other);
        int offset = orientation * groups.size();
        for (int id = std::max(begin, offset); id < std::min(end, offset + int(groups.size())); ++id) {
            Mask erased = groups[id - offset];
            search.nodes = 0;
            bool found = search.repair(erased);
            std::cerr << id << '\t' << search.candidates.size() << '\t' << search.nodes << '\t' << found << '\n';
            if (found) {
                int i = 0;
                for (Mask bits = erased; bits; bits &= bits - 1)
                    rows[std::countr_zero(bits)] = search.selected[i++];
                save(argv[6], orientation ? transpose(rows) : rows);
                return 0;
            }
        }
    }
    return 0;
}
