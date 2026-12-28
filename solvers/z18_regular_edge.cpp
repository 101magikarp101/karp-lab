// Test the corner degree profiles by exact search in the 10 by 10 block.
// Input lines list 10 row degrees then 10 column degrees, in descending order.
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
constexpr int width = 10;
using Profile = std::array<int, width>;
std::vector<Mask> bySize[width + 1];

struct Search {
    Profile degrees{}, residual{};
    Mask chosen[width]{};
    std::uint64_t visits = 0, solutions = 0;
    bool enumerate = false;

    bool visit(int depth, Mask tied) {
        ++visits;
        if (depth == width) {
            if (std::any_of(residual.begin(), residual.end(), [](int x) { return x != 0; }))
                return false;
            ++solutions;
            if (!enumerate) return true;
            for (int i = 0; i < width; ++i) {
                if (i) std::cout << '\t';
                std::cout << chosen[i];
            }
            std::cout << '\n';
            return false;
        }
        Mask required = 0, available = 0;
        int left = width - depth;
        for (int j = 0; j < width; ++j) {
            if (residual[j] < 0 || residual[j] > left) return false;
            if (residual[j] > 0) available |= 1u << j;
            if (residual[j] == left) required |= 1u << j;
        }
        for (Mask row : bySize[degrees[depth]]) {
            if ((row & available) != row || (row & required) != required) continue;
            if (depth && degrees[depth] == degrees[depth - 1] && row < chosen[depth - 1])
                continue;
            if (row & tied & ~(row << 1)) continue;
            bool ok = true;
            for (int i = 0; i < depth && ok; ++i) {
                Mask common = row & chosen[i];
                if (std::popcount(common) < 3) continue;
                for (int j = 0; j < i; ++j)
                    if (std::popcount(common & chosen[j]) >= 3) {
                        ok = false;
                        break;
                    }
            }
            if (!ok) continue;
            chosen[depth] = row;
            for (int j = 0; j < width; ++j) residual[j] -= (row >> j) & 1;
            if (visit(depth + 1, tied & ~(row ^ (row << 1)))) return true;
            for (int j = 0; j < width; ++j) residual[j] += (row >> j) & 1;
        }
        return false;
    }
};
}

int main(int argc, char** argv) {
    bool enumerate = argc == 2 && std::string(argv[1]) == "--all";
    if (argc != 1 && !enumerate) throw std::runtime_error("usage: z18_regular_edge [--all]");
    for (Mask m = 0; m < 1u << width; ++m) bySize[std::popcount(m)].push_back(m);
    int id = 0;
    while (true) {
        Search search;
        search.enumerate = enumerate;
        if (!(std::cin >> search.degrees[0])) break;
        for (int i = 1; i < width; ++i)
            if (!(std::cin >> search.degrees[i])) throw std::runtime_error("incomplete row degrees");
        for (int& d : search.residual)
            if (!(std::cin >> d)) throw std::runtime_error("incomplete column degrees");
        Mask tied = 0;
        for (int i = 0; i < width; ++i) {
            if (search.degrees[i] < 0 || search.degrees[i] > width ||
                search.residual[i] < 0 || search.residual[i] > width)
                throw std::runtime_error("degree out of range");
            if (i && search.residual[i] == search.residual[i - 1]) tied |= 1u << i;
        }
        bool found = search.visit(0, tied);
        if (enumerate) {
            std::cerr << id++ << '\t' << search.visits << '\t' << search.solutions << '\n';
            continue;
        }
        std::cout << id++ << '\t' << search.visits << '\t' << found;
        if (found) for (Mask row : search.chosen) std::cout << '\t' << row;
        std::cout << std::endl;
    }
}
