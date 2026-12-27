// Bounded construction search at 207. Failure of a sample says nothing
// about the existence of a partition. Input is the 13-mark affine library.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
constexpr int n = 207;
using Mask = __uint128_t;
using Small = std::uint64_t;
using Row = std::array<int, 13>;
struct Lift { int base, scale, offset; };

std::vector<Row> bases;
std::vector<Mask> masks;
std::vector<Lift> lifts;
std::string word;
std::mt19937_64 rng;
Small branches = 0, lookups = 0;
constexpr char colours[] = "0123456789ABCDEF";

Mask site(int x) {
    return Mask(1) << std::min(x, n - x);
}

void read() {
    for (std::string line; std::getline(std::cin, line);) {
        std::istringstream in(line);
        Row row;
        for (int& x : row)
            if (!(in >> x) || x < 0 || x >= n) throw std::runtime_error("bad library row");
        std::string extra;
        if (in >> extra) throw std::runtime_error("extra field");
        bases.push_back(row);
    }
    // Negation leaves projected supports unchanged.
    for (int u = 1; u <= n / 2; ++u) {
        if (std::gcd(u, n) != 1) continue;
        for (int i = 0; i < int(bases.size()); ++i) {
            for (int h = 0; h < n; ++h) {
                Mask mask = 0;
                for (int a : bases[i]) {
                    int x = (u * a + h) % n;
                    if (!x || (mask & site(x))) {
                        mask = 0;
                        break;
                    }
                    mask |= site(x);
                }
                if (mask) {
                    masks.push_back(mask);
                    lifts.push_back({i, u, h});
                }
            }
        }
    }
    if (masks.empty()) throw std::runtime_error("no eligible rows");
}

Mask put(Lift p, int i) {
    Mask used = 0;
    for (int a : bases[p.base]) {
        int x = (p.scale * a + p.offset) % n;
        if (word[x] != '.' || (x && word[n - x] != '.'))
            throw std::runtime_error("overlap in lifted solution");
        word[x] = colours[2 * i];
        if (x) word[n - x] = colours[2 * i + 1];
        used |= site(x);
    }
    return used;
}

// Pick the row containing 0 and two more disjoint rows. The first row's
// reflected class has just 12 marks. The remaining 65 sites are free pairs.
Mask sample() {
    word.assign(n, '.');
    int b = int(rng() % bases.size());
    Mask used = put({b, 1, n - bases[b][rng() % 13]}, 0);
    for (int i = 1; i <= 2; ++i) {
        int tries = 0;
        std::size_t j;
        do {
            if (++tries > 100000) throw std::runtime_error("could not sample a disjoint row");
            j = rng() % masks.size();
        } while (masks[j] & used);
        used |= put(lifts[j], i);
    }
    return used;
}

// Separate the rows touching one distinguished pair. The other 64
// coordinates can then be packed into one machine word.
struct Tail {
    std::array<Small, 104> code{};
    std::vector<Small> first, pool, second, third;
    std::unordered_set<Small> last;
    std::vector<int> live;
    Mask pivot;

    Small pack(Mask mask) const {
        Small out = 0;
        for (int i : {0, 64}) {
            Small part = Small(mask >> i);
            for (; part; part &= part - 1)
                out |= code[i + std::countr_zero(part)];
        }
        return out;
    }

    void prepare(Mask used) {
        first.clear();
        pool.clear();
        last.clear();
        live.clear();
        Mask remaining = ((Mask(1) << 104) - 1) ^ used;
        pivot = remaining & -remaining;
        int index = 0;
        for (int i = 0; i < 104; ++i) {
            Mask bit = Mask(1) << i;
            code[i] = bit & (remaining ^ pivot) ? Small(1) << index++ : 0;
        }
        if (index != 64) throw std::runtime_error("unexpected tail size");
        for (int j = 0; j < int(masks.size()); ++j) {
            if (used & masks[j]) continue;
            live.push_back(j);
            Small x = pack(masks[j]);
            if (masks[j] & pivot) first.push_back(x);
            else pool.push_back(x);
        }
        last.insert(pool.begin(), pool.end());
    }

    void recover(const std::array<Small, 5>& chosen) const {
        for (int i = 0; i < 5; ++i) {
            auto it = std::find_if(live.begin(), live.end(), [&](int j) {
                return bool(masks[j] & pivot) == (i == 0) && pack(masks[j]) == chosen[i];
            });
            if (it == live.end()) throw std::logic_error("missing lift");
            put(lifts[*it], 3 + i);
        }
    }

    static void filter(const std::vector<Small>& from, std::vector<Small>& to, Small used) {
        to.resize(from.size());
        std::size_t length = 0;
        for (Small x : from) {
            to[length] = x;
            length += !(used & x);
        }
        to.resize(length);
    }

    bool solve() {
        // At each level choose the row covering the first remaining site.
        for (Small a : first) {
            filter(pool, second, a);
            Small left = ~a;
            for (Small b : second) {
                if (!(b & (left & -left))) continue;
                ++branches;
                filter(second, third, b);
                Small rest = left ^ b;
                for (Small c : third) {
                    if (!(c & (rest & -rest))) continue;
                    Small pair = rest ^ c;
                    for (Small d : third) {
                        if ((d & c) || !(d & (pair & -pair))) continue;
                        ++lookups;
                        if (!last.contains(pair ^ d)) continue;
                        recover({a, b, c, d, pair ^ d});
                        return true;
                    }
                }
            }
        }
        return false;
    }
};
}

int main(int argc, char** argv) try {
    if (argc != 3) throw std::runtime_error("usage: reflect207 seed trials < library");
    Small seed = std::stoull(argv[1]);
    int limit = std::stoi(argv[2]);
    if (limit < 1) throw std::runtime_error("expected a positive trial count");
    read();
    rng.seed(seed);
    Tail tail;
    int done = 0;
    bool found = false;
    while (done < limit && !found) {
        ++done;
        tail.prepare(sample());
        found = tail.solve();
    }
    std::cerr << "{\"n\":207,\"seed\":" << seed << ",\"trials\":" << done
              << ",\"eligible\":" << masks.size() << ",\"branches\":" << branches
              << ",\"lookups\":" << lookups << ",\"found\":" << (found ? "true" : "false")
              << ",\"cpu_s\":" << double(std::clock()) / CLOCKS_PER_SEC << "}\n";
    if (found) std::cout << "cyclic\t207\t16\t0\t" << word << '\n';
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
