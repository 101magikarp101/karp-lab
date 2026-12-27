// Pack four rows of orbit representatives and develop them into 16 colours.
// The actions and short orbits for these three orders are in docs/cyclic16.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Row = std::vector<int>;
using Distances = __uint128_t;

int n;
int orbit[206];
std::vector<Row> members;
std::unordered_map<Mask, Row> rows;
std::set<Mask> anchors;
std::uint64_t tested = 0;
constexpr char alphabet[] = "0123456789ABCDEF";

std::array<int, 4> images(int x) {
    if (n == 204) return {x, (x + 51) % n, (x + 102) % n, (x + 153) % n};
    if (n == 205) return {x, 32 * x % n, (n - x) % n, (n - 32 * x % n) % n};
    return {x, (n - x) % n, (x + 103) % n, (309 - x) % n};
}

void partition() {
    std::fill_n(orbit, n, -1);
    for (int x = 0; x < n; ++x) {
        if (orbit[x] >= 0) continue;
        int index = int(members.size());
        auto& sites = members.emplace_back();
        for (int y : images(x)) {
            if (orbit[y] >= 0) continue;
            orbit[y] = index;
            sites.push_back(y);
        }
    }
}

// Each possible support needs only one lift. For 205 and 206 a cover must
// have a row hitting the orbit of 0. Scaling by a unit preserves the orbits
// as a partition, so that row may use scale 1. At 204 even translation
// preserves the partition, so normalize the first row completely.
void add(const Row& base) {
    for (int u = 1; u < n; ++u) {
        if (std::gcd(u, n) != 1) continue;
        Row scaled;
        for (int x : base) scaled.push_back(x * u % n);
        for (int t = 0; t < (n == 204 ? 51 : n); ++t) {
            Mask support = 0;
            for (int x : scaled) {
                Mask bit = Mask(1) << orbit[(x + t) % n];
                if (support & bit) break;
                support |= bit;
            }
            if (std::popcount(support) != 13) continue;
            if (u == 1 && (n == 204 ? t == 0 : (support & 1) != 0))
                anchors.insert(support);
            auto [it, fresh] = rows.try_emplace(support);
            if (fresh) {
                for (int x : scaled) it->second.push_back((x + t) % n);
            }
        }
    }
}

// At 204 the last 12 cosets are known. Choose one of their four sites
// apiece, testing circular distances. Translation by 51 lets us fix the
// first choice. The distance 102 is reserved to exclude antipodes.
bool lift(Mask remaining, Row& row, Distances used) {
    if (!remaining) return true;
    for (int x : members[std::countr_zero(remaining)]) {
        Distances next = used;
        bool legal = true;
        for (int y : row) {
            int d = std::abs(x - y);
            Distances bit = Distances(1) << std::min(d, n - d);
            if (next & bit) {
                legal = false;
                break;
            }
            next |= bit;
        }
        if (legal) {
            row.push_back(x);
            if (lift(remaining & (remaining - 1), row, next)) return true;
            row.pop_back();
        }
        if (row.empty()) break;
    }
    return false;
}

void put(std::string& word, const Row& row, int colour) {
    for (int x : row) {
        auto sites = images(x);
        for (int i = 0; i < 4; ++i) {
            // On a short orbit leave a repeated site in its first class.
            if (word[sites[i]] == '.') word[sites[i]] = alphabet[colour + i];
        }
    }
}

bool search(std::string& word) {
    Mask full = (Mask(1) << members.size()) - 1;
    std::vector<Mask> pool;
    for (const auto& item : rows) pool.push_back(item.first);
    std::sort(pool.begin(), pool.end());
    for (Mask first : anchors) {
        std::vector<Mask> live;
        for (Mask m : pool) if (!(m & first)) live.push_back(m);
        Mask left = full ^ first;
        Mask pivot = left & -left;
        for (Mask a : live) {
            // If all three remaining rows have equal size, one covers pivot.
            if (n != 204 && !(a & pivot)) continue;
            for (Mask b : live) {
                if (a & b) continue;
                Mask c = left ^ a ^ b;
                if (n == 204 ? a > b : b > c) continue;
                ++tested;
                Row last;
                if (n == 204) {
                    if (!lift(c, last, Distances(1) << 102)) continue;
                } else {
                    auto it = rows.find(c);
                    if (it == rows.end()) continue;
                    last = it->second;
                }
                put(word, rows.at(first), 0);
                put(word, rows.at(a), 4);
                put(word, rows.at(b), 8);
                put(word, last, 12);
                return true;
            }
        }
    }
    return false;
}
}

int main(int argc, char** argv) try {
    if (argc != 2) throw std::runtime_error("usage: develop n < 13-mark-library");
    n = std::stoi(argv[1]);
    if (n < 204 || n > 206) throw std::runtime_error("expected 204, 205 or 206");
    partition();
    for (std::string line; std::getline(std::cin, line);) {
        std::istringstream in(line);
        Row base;
        for (int x; in >> x;) {
            if (x < 0 || x >= n) throw std::runtime_error("mark out of range");
            base.push_back(x);
        }
        if (!in.eof() || base.size() != 13) throw std::runtime_error("bad library row");
        add(base);
    }
    std::string word(n, '.');
    bool found = search(word);
    std::cerr << "{\"n\":" << n << ",\"q\":" << members.size() << ",\"rows\":" << rows.size()
              << ",\"anchors\":" << anchors.size() << ",\"tested\":" << tested
              << ",\"found\":" << (found ? "true" : "false")
              << ",\"cpu_s\":" << double(std::clock()) / CLOCKS_PER_SEC << "}\n";
    if (found) std::cout << "cyclic\t" << n << "\t16\t0\t" << word << '\n';
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
