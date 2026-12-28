// Independent raw-core completion using capacities of four-column sets.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Mask = unsigned;
constexpr int width = 11, limit = 1 << width, quadCount = 330;
std::array<std::vector<int>, limit> quadruples;
std::array<std::vector<Mask>, 9> bySize;

void prepare() {
    std::vector<Mask> masks;
    for (Mask m = 0; m < limit; ++m)
        if (std::popcount(m) == 4) masks.push_back(m);
    for (Mask m = 0; m < limit; ++m) {
        int degree = std::popcount(m);
        if (degree >= 4 && degree <= 8) bySize[degree].push_back(m);
        if (degree > 8) continue;
        for (int i = 0; i < int(masks.size()); ++i)
            if ((m & masks[i]) == masks[i]) quadruples[m].push_back(i);
    }
}

struct Search {
    std::array<int, quadCount> capacity{};
    std::array<int, width> column{};
    std::uint64_t nodes = 0, cores = 0;
    std::array<Mask, 17> core{};
    int id;
    bool listCores;

    void writeCore() const {
        std::cout << id;
        for (Mask row : core) std::cout << '\t' << row;
        std::cout << '\n';
    }

    bool canPlace(Mask m) {
        for (int q : quadruples[m]) if (!capacity[q]) return false;
        return true;
    }

    void place(Mask m, int delta) {
        for (int q : quadruples[m]) capacity[q] -= delta;
        for (Mask s = m; s; s &= s - 1) column[std::countr_zero(s)] += delta;
    }

    bool visit(int left, int weight, int cap, Mask least) {
        ++nodes;
        Mask required = 0, allowed = limit - 1;
        int need = 0, room = 0;
        for (int i = 0; i < width; ++i) {
            if (column[i] > 11 || column[i] + left < 9) return false;
            if (column[i] + left == 9) required |= 1u << i;
            if (column[i] == 11) allowed &= ~(1u << i);
            need += std::max(0, 9 - column[i]);
            room += std::min(left, 11 - column[i]);
        }
        if (weight < need || weight > room) return false;
        if (!left) {
            if (weight != 0) return false;
            ++cores;
            if (listCores) writeCore();
            return !listCores;
        }
        int low = std::max(4, (weight + left - 1) / left);
        for (int d = std::min(cap, weight - 4 * (left - 1)); d >= low; --d)
            for (Mask m : bySize[d]) {
                if ((d == cap && m < least) || (m & required) != required
                    || (m & allowed) != m || !canPlace(m)) continue;
                core[17 - left] = m;
                place(m, 1);
                if (visit(left - 1, weight - d, d, m)) return true;
                place(m, -1);
            }
        return false;
    }

    bool run(const std::vector<Mask>& rows) {
        capacity.fill(2);
        int missing = 119 - int(rows.size());
        for (std::size_t i = 0; i < rows.size(); ++i) {
            Mask m = rows[i];
            core[i] = m | limit;
            if (m >= limit || std::popcount(m) < 3 || std::popcount(m) > 7 || !canPlace(m))
                throw std::runtime_error("invalid input corner");
            place(m, 1);
            missing -= std::popcount(m);
        }
        return visit(17 - int(rows.size()), missing, 8, 0);
    }
};
}

int main(int argc, char** argv) {
    int height = 11;
    bool haveHeight = false;
    bool listCores = false;
    for (int i = 1; i < argc; ++i) {
        if (std::string_view(argv[i]) == "--list-cores" && !listCores) {
            listCores = true;
        } else if (!haveHeight) {
            height = std::stoi(argv[i]);
            haveHeight = true;
        } else {
            throw std::invalid_argument("extra corner height");
        }
    }
    if (argc > 3 || height < 9 || height > 11)
        throw std::invalid_argument("usage: z18_load119_wing_finish [height] [--list-cores]");
    prepare();
    int id = 0;
    std::vector<Mask> rows(height);
    while (std::cin >> rows[0]) {
        for (int i = 1; i < height; ++i)
            if (!(std::cin >> rows[i])) throw std::runtime_error("incomplete corner");
        Search search;
        search.id = id++;
        search.listCores = listCores;
        search.run(rows);
        auto& summary = listCores ? std::cerr : std::cout;
        summary << search.id << '\t' << search.nodes << '\t' << search.cores << std::endl;
    }
}
