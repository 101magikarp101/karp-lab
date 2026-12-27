// Enumerate invariant 13-sets for the three linear involutions at 207.
// No affine library or canonical representatives are used.
#include <array>
#include <bitset>
#include <iostream>
#include <vector>

namespace {
constexpr int n = 207;
using Marks = std::array<int, 13>;
using Sums = std::bitset<n>;
Marks marks;
std::vector<std::array<int, 2>> orbits;
long long nodes;

// Append x, rejecting a repeated unordered sum (including doubles).
bool append(int k, int x, Sums& sums) {
    marks[k] = x;
    for (int i = 0; i <= k; ++i) {
        int s = (x + marks[i]) % n;
        if (sums[s]) return false;
        sums.set(s);
    }
    return true;
}

bool search(int begin, int k, Sums sums) {
    ++nodes;
    if (k == 13) return true;
    for (int j = begin; j < int(orbits.size()); ++j) {
        auto [x, y] = orbits[j];
        // Two-element orbits precede singletons.
        if (int(orbits.size()) - j < (13 - k + 1) / 2) break;
        int size = 1 + (x != y);
        if (k + size > 13) continue;
        Sums next = sums;
        if (!append(k, x, next)) continue;
        if (x != y && !append(k + 1, y, next)) continue;
        if (search(j + 1, k + size, next)) return true;
    }
    return false;
}
}

int main() {
    for (int u = 2; u < n; ++u) {
        if (u * u % n != 1) continue;
        orbits.clear();
        nodes = 0;
        for (int x = 0; x < n; ++x)
            if (x < u * x % n) orbits.push_back({x, u * x % n});
        for (int x = 0; x < n; ++x)
            if (x == u * x % n) orbits.push_back({x, x});
        if (search(0, 0, {})) {
            for (int x : marks) std::cerr << x << ' ';
            return 1;
        }
        std::cout << "u=" << u << " orbits=" << orbits.size()
                  << " nodes=" << nodes << " empty\n";
    }
}
