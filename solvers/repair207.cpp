// Free six full classes and both short classes of a punctured word.
// Count the maximum number of disjoint full rows among those 103 sites.
#include "clique8.hpp"
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>

int main(int argc, char **argv) try {
    using Row = std::bitset<207>;
    std::string family, word, labels = "0123456789ABCDEFG";
    int n, k, j;
    if (argc != 2 || !(std::ifstream(argv[1]) >> family >> n >> k >> j >> word) ||
        family != "cyclic" || n != 207 || k != 17 || j != 0 || word.size() != 207)
        throw std::runtime_error("expected punctured word");
    int touch[207]{}, size[17]{};
    for (int x = 0; x < 207; ++x) {
        auto c = labels.find(word[x]);
        if (c == std::string::npos) throw std::runtime_error("unknown label");
        ++size[c];
        if (c < 14) touch[x] = 1 << c;
    }
    for (int c = 0; c < 17; ++c)
        if (size[c] != (c < 14 ? 13 : c < 16 ? 12 : 1))
            throw std::runtime_error("wrong class size");

    // Group each affine row by the full classes it meets. Keep all
    // multipliers here, including -1, with no symmetry assumed.
    std::vector<std::vector<Row>> bins(1<<14);
    int bases = 0;
    std::array<int,13> base;
    while (std::cin >> base[0]) {
        for (int i = 1; i < 13; ++i)
            if (!(std::cin >> base[i])) throw std::runtime_error("bad base");
        ++bases;
        for (int a : base) if (a < 0 || a >= 207) throw std::runtime_error("bad mark");
        for (int u = 1; u < 207; ++u) if (std::gcd(u,207)==1)
            for (int h = 0; h < 207; ++h) {
                int hit = 0;
                for (int a : base) hit |= touch[(u*a+h)%207];
                if (std::popcount(unsigned(hit)) > 6) continue;
                Row row;
                for (int a : base) row.set((u*a+h)%207);
                bins[hit].push_back(row);
            }
    }
    if (bases != 493 || !std::cin.eof()) throw std::runtime_error("expected 493 bases");
    Clique8 solver;
    int cases = 0, largest = 0, best = 0;
    long long total = 0;
    for (unsigned mask = 0; mask < (1<<14); ++mask) {
        if (std::popcount(mask) != 6) continue;
        std::vector<Row> rows;
        for (unsigned s = mask;; s = (s-1)&mask) {
            rows.insert(rows.end(),bins[s].begin(),bins[s].end());
            if (!s) break;
        }
        int count = solver.solve(rows);
        if (count < 6 || count > 7) throw std::runtime_error("inconsistent maximum");
        std::cout << mask << '\t' << rows.size() << '\t' << count << '\n';
        total += rows.size();
        largest = std::max(largest,int(rows.size()));
        best = std::max(best,count);
        ++cases;
    }
    std::cerr << "cases " << cases << " total " << total << " largest " << largest
              << " maximum " << best << '\n';
} catch (const std::exception& err) {
    std::cerr << err.what() << '\n';
    return 1;
}
