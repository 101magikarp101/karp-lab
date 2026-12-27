// Independent search at odd orders using only undirected circular distances.
// See docs/obstruction.md for the three cases and the candidate invariant.
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

namespace {
constexpr int Max = 255;
using Distances = __uint128_t;
using Points = std::bitset<Max>;

struct Candidate {
    int point;
    Distances edges;  // distances from this point to the entire prefix
};

int p, goal;
bool list_all;
std::uint64_t witnesses;
Distances edge[Max][Max];
Points banned[Max][Max];
int marks[Max];
std::uint64_t visits[Max];

// Exclude every affine image of {0,1,t}, in all three choices of last point.
void exclude(int t) {
    for (int a = 0; a < p; ++a) {
        for (int d = 1; d < p; ++d) {
            if (std::gcd(d, p) != 1) continue;
            int b = (a + d) % p;
            int c = (a + t * d) % p;
            banned[a][b].set(c);
            banned[b][c].set(a);
            banned[c][a].set(b);
            banned[b][a].set(c);
            banned[c][b].set(a);
            banned[a][c].set(b);
        }
    }
}

// Each candidate would be legal alone. Check exactly the new edges
// when both x and y are added, retaining their increasing order.
bool extend(int depth, const Points& prefix, Distances used,
            const Candidate* pool, int count, int forced) {
    ++visits[depth];
    Candidate next[Max];
    int needed = goal - depth;
    for (int i = 0; i <= count - needed; ++i) {
        auto [x, fromX] = pool[i];
        if (forced && x != forced) continue;
        marks[depth] = x;
        if (needed == 1) {
            if (!list_all) return true;
            ++witnesses;
            for (int j = 0; j < goal; ++j) std::cout << marks[j] << (j+1 == goal ? '\n' : ' ');
            continue;
        }

        int size = 0;
        Distances taken = used | fromX;
        for (int j = i + 1; j < count; ++j) {
            auto [y, fromY] = pool[j];
            Distances xy = edge[x][y];
            if ((fromX & fromY) || (xy & (taken | fromY))) continue;
            if ((banned[x][y] & prefix).any()) continue;
            next[size++] = {y, fromY | xy};
        }
        if (size < needed - 1) continue;
        Points larger = prefix;
        larger.set(x);
        if (extend(depth + 1, larger, taken, next, size, 0)) return true;
    }
    return false;
}

bool run(int forced) {
    std::fill_n(visits, Max, 0);
    marks[0] = 0;
    marks[1] = 1;
    Points prefix;
    prefix.set(0).set(1);
    Candidate pool[Max];
    int count = 0;
    for (int x = 2; x < p; ++x) {
        Distances a = edge[x][0], b = edge[x][1];
        if (a == b || ((a | b) & edge[0][1]) || banned[0][1].test(x)) continue;
        pool[count++] = {x, a | b};
    }
    return extend(2, prefix, edge[0][1], pool, count, forced);
}
}

int main(int argc, char** argv) try {
    list_all = argc == 4 && std::string(argv[3]) == "--list";
    bool unit_count = list_all || (argc == 4 && std::string(argv[3]) == "--units");
    std::ostream& log = list_all ? std::cerr : std::cout;
    if (argc != 3 && !unit_count)
        throw std::runtime_error("usage: distances modulus marks [--units|--list]");
    p = std::stoi(argv[1]);
    goal = std::stoi(argv[2]);
    if (p < 5 || p > (unit_count ? Max : 191) || p % 2 == 0 || goal < 3 || goal > Max)
        throw std::runtime_error("outside supported odd range");
    int nonunits = 0;
    for (int d = 1; d < p; ++d) nonunits += std::gcd(d, p) != 1;
    if (!unit_count && nonunits) throw std::runtime_error("use --units for composite orders");
    // Every ordered pair has a distinct nonzero difference. At least one
    // must be a unit before we are allowed to fix 0 and 1.
    if (goal * (goal - 1) <= nonunits)
        throw std::runtime_error("count does not guarantee a unit difference");
    for (int a = 0; a < p; ++a) {
        for (int b = 0; b < p; ++b) {
            int d = std::abs(a - b);
            edge[a][b] = Distances(1) << std::min(d, p - d);
        }
    }

    bool found = false;
    for (int t : {3, 4, 0}) {
        found = run(t);
        log << "{\"forced\":" << t << ",\"nodes\":[";
        for (int i = 2; i < goal; ++i) log << (i == 2 ? "" : ",") << visits[i];
        log << "],\"cpu_s\":" << double(std::clock()) / CLOCKS_PER_SEC << "}\n"
                  << std::flush;
        if (found) break;
        if (t) exclude(t);
    }
    if (list_all) {
        log << "{\"p\":" << p << ",\"goal\":" << goal << ",\"witnesses\":" << witnesses
            << ",\"complete\":true}\n";
        return 0;
    }
    log << "{\"p\":" << p << ",\"goal\":" << goal << ",\"result\":\""
              << (found ? "exists" : "empty") << "\",\"witness\":[";
    if (found)
        for (int i = 0; i < goal; ++i) log << (i ? "," : "") << marks[i];
    log << "]}\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
