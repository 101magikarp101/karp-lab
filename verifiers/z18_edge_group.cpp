// Canonicalize 10-by-10 corners by bipartite color refinement.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <unordered_map>
#include <utility>

namespace {
using Mask = unsigned;
constexpr int width = 10, limit = 1 << width;
using Lines = std::array<Mask, width>;
using Colors = std::array<int, width>;
using Key = std::array<std::uint64_t, 2>;
struct Labeling {
    Key key;
    Colors rows, columns;
};

Lines transpose(const Lines& rows) {
    Lines columns{};
    for (int i = 0; i < width; ++i)
        for (Mask bits = rows[i]; bits; bits &= bits - 1)
            columns[std::countr_zero(bits)] |= 1u << i;
    return columns;
}

Colors refine(const Lines& lines, const Colors& own, const Colors& opposite) {
    std::array<std::pair<std::uint64_t,int>, width> labels;
    for (int i = 0; i < width; ++i) {
        std::uint64_t value = std::uint64_t(own[i]) << (4 * width);
        for (Mask bits = lines[i]; bits; bits &= bits - 1)
            value += std::uint64_t(1) << (4 * opposite[std::countr_zero(bits)]);
        labels[i] = {value, i};
    }
    std::sort(labels.begin(), labels.end());
    Colors colors;
    int current = 0;
    colors[labels[0].second] = current;
    for (int i = 1; i < width; ++i) {
        if (labels[i-1].first != labels[i].first) ++current;
        colors[labels[i].second] = current;
    }
    return colors;
}

void stabilize(const Lines& rows, const Lines& cols, Colors& rowColors, Colors& colColors) {
    while (true) {
        auto nextRows = refine(rows, rowColors, colColors);
        auto nextCols = refine(cols, colColors, rowColors);
        if (nextRows == rowColors && nextCols == colColors) return;
        rowColors = nextRows;
        colColors = nextCols;
    }
}

Labeling canonical(const Lines& rows, const Lines& cols, Colors rowColors, Colors colColors) {
    stabilize(rows, cols, rowColors, colColors);
    std::array<int, width> sizes{};
    for (int color : rowColors) ++sizes[color];
    int split = -1;
    for (int color = 0; color < width; ++color)
        if (sizes[color] > 1 && (split < 0 || sizes[color] < sizes[split])) split = color;

    if (split < 0) {
        Labeling result{};
        Lines ordered{};
        for (int i = 0; i < width; ++i) {
            ordered[rowColors[i]] = rows[i];
            result.rows[rowColors[i]] = i;
        }
        auto columns = transpose(ordered);
        std::array<std::pair<Mask,int>, width> orderedColumns;
        for (int j = 0; j < width; ++j) orderedColumns[j] = {columns[j], j};
        std::sort(orderedColumns.begin(), orderedColumns.end());
        for (int j = 0; j < width; ++j) {
            result.key[j / 5] = (result.key[j / 5] << width) | orderedColumns[j].first;
            result.columns[j] = orderedColumns[j].second;
        }
        return result;
    }

    Labeling least{{UINT64_MAX, UINT64_MAX}, {}, {}};
    std::array<bool, limit> tried{};
    for (int i = 0; i < width; ++i) {
        if (rowColors[i] != split || tried[rows[i]]) continue;
        tried[rows[i]] = true;
        Colors next = rowColors;
        // Keep the old class order and give the selected row its
        // own class at the beginning of the split class.
        for (int j = 0; j < width; ++j)
            if (j != i && rowColors[j] >= split) ++next[j];
        auto result = canonical(rows, cols, next, colColors);
        if (result.key < least.key) least = result;
    }
    return least;
}

struct Hash {
    std::size_t operator()(const Key& key) const {
        return std::hash<std::uint64_t>{}(key[0] ^ std::rotl(key[1], 29));
    }
};
}

int main(int argc, char** argv) {
    if (argc > 2) throw std::invalid_argument("usage: z18_edge_group [permutation-output]");
    std::ofstream maps;
    if (argc == 2) {
        maps.open(argv[1]);
        if (!maps) throw std::runtime_error("could not open permutation file");
    }
    struct Representative {
        unsigned index;
        Colors rows, columns;
    };
    std::unordered_map<Key, Representative, Hash> seen;
    Lines rows;
    unsigned total = 0;
    while (std::cin >> rows[0]) {
        if (rows[0] >= limit) throw std::invalid_argument("invalid row mask");
        for (int i = 1; i < width; ++i)
            if (!(std::cin >> rows[i]) || rows[i] >= limit)
                throw std::invalid_argument("invalid row mask");
        auto label = canonical(rows, transpose(rows), {}, {});
        auto [it, fresh] = seen.try_emplace(label.key, Representative{unsigned(seen.size()), label.rows, label.columns});
        if (maps) {
            Colors r, c;
            auto& representative = it->second;
            for (int j = 0; j < width; ++j) {
                r[representative.rows[j]] = label.rows[j];
                c[representative.columns[j]] = label.columns[j];
            }
            maps << total << '\t' << representative.index;
            for (int value : r) maps << '\t' << value;
            for (int value : c) maps << '\t' << value;
            maps << '\n';
        }
        ++total;
        if (!fresh) continue;
        for (int i = 0; i < width; ++i)
            std::cout << rows[i] << (i + 1 == width ? '\n' : '\t');
    }
    if (maps.is_open() && !maps) throw std::runtime_error("could not write permutations");
    std::cerr << total << '\t' << seen.size() << '\n';
}
