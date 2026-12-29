// Verify that every input corner has a recorded permutation from a representative.
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int size = 10, limit = 1 << size;
using Rows = std::array<unsigned, size>;

bool read(std::istream& input, Rows& rows) {
    if (!(input >> rows[0])) return false;
    if (rows[0] >= limit) throw std::invalid_argument("invalid mask");
    for (int i = 1; i < size; ++i)
        if (!(input >> rows[i]) || rows[i] >= limit) throw std::invalid_argument("invalid mask");
    return true;
}

Rows permutation(std::istream& input) {
    Rows result;
    unsigned seen = 0;
    for (auto& value : result) {
        if (!(input >> value) || value >= size || (seen >> value & 1))
            throw std::invalid_argument("not a permutation");
        seen |= 1u << value;
    }
    return result;
}
}

int main(int argc, char** argv) {
    if (argc != 4) throw std::invalid_argument("usage: z18_edge_group_maps corners representatives maps");
    std::ifstream original(argv[1]), reduced(argv[2]), maps(argv[3]);
    if (!original || !reduced || !maps) throw std::runtime_error("missing input file");
    std::vector<Rows> representatives;
    Rows rows;
    while (read(reduced, rows)) representatives.push_back(rows);
    std::size_t i = 0;
    while (read(original, rows)) {
        std::size_t index, chosen;
        if (!(maps >> index >> chosen) || index != i || chosen >= representatives.size())
            throw std::runtime_error("missing or invalid representative index");
        auto r = permutation(maps), c = permutation(maps);
        for (int j = 0; j < size; ++j)
            for (int k = 0; k < size; ++k)
                if (((rows[r[j]] >> c[k]) & 1) != ((representatives[chosen][j] >> k) & 1))
                    throw std::runtime_error("corner permutation does not match");
        ++i;
    }
    std::string extra;
    if (maps >> extra) throw std::runtime_error("extra permutations");
    std::cout << i << '\t' << representatives.size() << '\n';
}
