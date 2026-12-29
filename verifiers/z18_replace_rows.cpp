// Independent repair verifier using intersections of fixed rows.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = unsigned;
constexpr int width = 18;
constexpr Mask limit = 1u << width;
using Grid = std::array<Mask, width>;
std::array<std::vector<Mask>, width + 1> bySize;

Grid read(const char* path) {
    std::ifstream in(path);
    Grid result{};
    for (auto& row : result) {
        for (int j = 0; j < width; ++j) {
            char bit;
            if (!(in >> bit) || (bit != '0' && bit != '1')) throw std::invalid_argument("invalid matrix");
            row |= Mask(bit == '1') << j;
        }
    }
    return result;
}

Grid transpose(const Grid& input) {
    Grid result{};
    for (int i = 0; i < width; ++i)
        for (int j = 0; j < width; ++j)
            result[j] |= ((input[i] >> j) & 1) << i;
    return result;
}

bool forbidden(Mask mask, const std::vector<Mask>& overlaps) {
    return std::any_of(overlaps.begin(), overlaps.end(),
                       [&](Mask common) { return std::popcount(mask & common) >= 4; });
}

struct Check {
    std::vector<Mask> fixed, pairs, triples, options;
    std::array<Mask, 7> selected{};
    int lines;

    bool choose(int depth, int start, int weight) {
        if (depth == lines) return weight <= 0;
        for (int i = start; i < int(options.size()); ++i) {
            Mask row = options[i];
            int degree = std::popcount(row);
            if (degree * (lines - depth) < weight) break;
            bool ok = true;
            for (int j = 0; j < depth && ok; ++j) {
                Mask pair = row & selected[j];
                if (std::popcount(pair) < 4) continue;
                if (forbidden(pair, pairs)) {
                    ok = false;
                    break;
                }
                for (int k = 0; k < j && ok; ++k) {
                    Mask triple = pair & selected[k];
                    if (std::popcount(triple) < 4) continue;
                    if (forbidden(triple, fixed)) {
                        ok = false;
                        break;
                    }
                    for (int l = 0; l < k && ok; ++l)
                        ok = std::popcount(triple & selected[l]) < 4;
                }
            }
            if (!ok) continue;
            selected[depth] = row;
            if (choose(depth + 1, i, weight - degree)) return true;
        }
        return false;
    }

    bool run(const Grid& rows, Mask replace, int weight) {
        lines = std::popcount(replace);
        for (int i = 0; i < width; ++i) if (!(replace >> i & 1)) {
            fixed.push_back(rows[i]);
            weight -= std::popcount(rows[i]);
        }
        for (int i = 0; i < int(fixed.size()); ++i)
            for (int j = 0; j < i; ++j) {
                Mask pair = fixed[i] & fixed[j];
                if (std::popcount(pair) < 4) continue;
                pairs.push_back(pair);
                for (int k = 0; k < j; ++k) {
                    Mask triple = pair & fixed[k];
                    if (std::popcount(triple) < 4) continue;
                    triples.push_back(triple);
                    for (int l = 0; l < k; ++l)
                        if (std::popcount(triple & fixed[l]) >= 4) return false;
                }
            }
        std::sort(triples.begin(), triples.end(), [](Mask a, Mask b) {
            return std::popcount(a) > std::popcount(b)
                || (std::popcount(a) == std::popcount(b) && a < b);
        });
        triples.erase(std::unique(triples.begin(), triples.end()), triples.end());

        int top = 0;
        for (int d = width; d >= (top ? std::max(0, weight - (lines - 1) * top) : 0); --d) {
            if (!top && d * lines < weight) break;
            for (Mask candidate : bySize[d]) {
                if (!forbidden(candidate, triples)) options.push_back(candidate);
            }
            if (!options.empty() && top == 0) top = d;
        }
        return choose(0, 0, weight);
    }
};
}

int main(int argc, char** argv) {
    if (argc != 6) throw std::invalid_argument("usage: check_z18_replace_rows matrix lines target begin end");
    Grid base = read(argv[1]);
    int lines = std::stoi(argv[2]), target = std::stoi(argv[3]);
    int begin = std::stoi(argv[4]), end = std::stoi(argv[5]);
    if (lines < 2 || lines > 7 || begin < 0 || begin >= end) throw std::invalid_argument("invalid search range");
    for (Mask mask = 0; mask < limit; ++mask) bySize[std::popcount(mask)].push_back(mask);
    std::vector<Mask> groups;
    for (Mask mask = 0; mask < limit; ++mask) if (std::popcount(mask) == lines) groups.push_back(mask);
    if (end > 2 * int(groups.size())) throw std::invalid_argument("range outside group table");
    for (int id = begin; id < end; ++id) {
        if (id == int(groups.size()) || (id == begin && id > int(groups.size()))) base = transpose(base);
        Check check;
        std::cout << id << '\t' << check.run(base, groups[id % groups.size()], target) << '\n';
    }
}
