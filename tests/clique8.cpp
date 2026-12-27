#include "../solvers/clique8.hpp"
#include <bitset>
#include <iostream>
#include <random>

using Mask = std::bitset<207>;
using List = std::vector<Mask>;
int brute(const List& rows, Mask used = {}, int i = 0) {
    int best = 0;
    for (; i < int(rows.size()); ++i)
        if ((rows[i]&used).none())
            best = std::max(best,1+brute(rows,used|rows[i],i+1));
    return best;
}
int main() {
    Clique8 graph;
    std::mt19937_64 rng(207);
    for (int i = 0; i < 500; ++i) {
        List rows(i%17);
        for (auto& m : rows)
            for (int j = 0; j < 1+i%12; ++j) m.set(rng()%207);
        if (graph.solve(rows) != std::min(brute(rows),8)) return 1;
    }
    for (int n : {65,513,1001,1400,1800,5200}) {
        // Every row except the first hits one of six sites. Scatter
        // the singleton witnesses through several 64-bit words.
        List rows(n);
        rows[0].set(206);
        for (int i = 1; i < n; ++i)
            rows[i] = Mask(63).set(7+rng()%199);
        for (int j = 0; j < 6; ++j) rows[1+j*(n/6)].reset().set(j);
        if (graph.solve(rows) != 7) return 1;
        rows.push_back(Mask().set(6));
        if (graph.solve(rows) != 8) return 1;
    }
    std::cout << "PASS 512 clique controls\n";
}
