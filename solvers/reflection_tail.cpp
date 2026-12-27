// Complete a reflection-invariant core with two or three pairs of 12-sets.
// Enumerate just the remaining sites instead of a library for the full group.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Distances = __uint128_t;
using Row = std::array<int, 12>;
struct Candidate {
    int x;
    Distances edges;
};
struct Entry {
    Mask mask;
    Row points;
};

int n, slot[256];
Distances edge[256][256];
Row path;
std::vector<Entry> rows;
Mask visits = 0;
constexpr char alphabet[] = "0123456789ABCDEF";

int mirror(int x) {
    return (1 - n % 2 + n - x) % n;
}

// The pool is in orbit order. Only one orientation of the first occupied
// pair is needed, since reflection exchanges the two resulting classes.
void enumerate(int depth, Distances used, Mask occupied, const Candidate* pool, int size) {
    ++visits;
    Candidate next[72];
    for (int i = 0; i <= size - (12 - depth); ++i) {
        auto [x, fromX] = pool[i];
        if (depth == 0 && x > mirror(x)) continue;
        path[depth] = x;
        Mask mask = occupied | (Mask(1) << slot[x]);
        if (depth == 11) {
            rows.push_back({mask, path});
            continue;
        }
        int count = 0;
        Distances taken = used | fromX;
        for (int j = i + 1; j < size; ++j) {
            auto [y, fromY] = pool[j];
            if (slot[x] == slot[y]) continue;
            Distances xy = edge[x][y];
            if ((fromX & fromY) || ((taken | fromY) & xy)) continue;
            next[count++] = {y, fromY | xy};
        }
        if (count >= 11 - depth)
            enumerate(depth + 1, taken, mask, next, count);
    }
}

void put(std::string& word, const Entry& row, int colour) {
    for (int x : row.points) {
        word[x] = alphabet[colour];
        word[mirror(x)] = alphabet[colour + 1];
    }
}

bool complete(std::string& word, int orbits) {
    // A chosen row must cover orbit zero. Any one lift of the last
    // complementary support suffices, even if several share its mask.
    std::unordered_map<Mask, const Entry*> last;
    for (const auto& row : rows) last[row.mask] = &row;
    Mask full = (Mask(1) << orbits) - 1;
    for (const auto& first : rows) {
        if (!(first.mask & 1)) continue;
        Mask rest = full ^ first.mask;
        if (orbits == 24) {
            auto it = last.find(rest);
            if (it == last.end()) continue;
            put(word, first, 12);
            put(word, *it->second, 14);
            return true;
        }
        for (const auto& second : rows) {
            if (second.mask & first.mask) continue;
            auto it = last.find(rest ^ second.mask);
            if (it == last.end()) continue;
            put(word, first, 10);
            put(word, second, 12);
            put(word, *it->second, 14);
            return true;
        }
    }
    return false;
}
}

int main(int argc, char** argv) try {
    if (argc != 2) throw std::runtime_error("usage: reflection_tail core");
    std::string word = argv[1];
    n = int(word.size());
    int open = int(std::count(word.begin(), word.end(), '.'));
    if (n > 255 || (open != 48 && open != 72))
        throw std::runtime_error("expected 48 or 72 uncoloured sites");
    int orbits = 0;
    Candidate pool[72];
    for (int x = 0; x < n; ++x) {
        if (word[x] != '.') {
            if (std::string(alphabet, 16 - open / 12).find(word[x]) == std::string::npos)
                throw std::runtime_error("bad core label");
            continue;
        }
        int y = mirror(x);
        if (y == x || word[y] != '.') throw std::runtime_error("broken orbit");
        if (x > y) continue;
        slot[x] = slot[y] = orbits;
        pool[2 * orbits] = {x, 0};
        pool[2 * orbits + 1] = {y, 0};
        ++orbits;
    }
    for (int x = 0; x < n; ++x) {
        for (int y = 0; y < n; ++y) {
            int d = std::abs(x - y);
            edge[x][y] = Distances(1) << std::min(d, n - d);
        }
    }
    // A pair of antipodes would repeat its own directed difference.
    Distances forbidden = n % 2 ? 0 : Distances(1) << (n / 2);
    enumerate(0, forbidden, 0, pool, open);
    bool found = complete(word, orbits);
    std::cerr << "{\"n\":" << n << ",\"q\":" << orbits << ",\"rows\":" << rows.size()
              << ",\"nodes\":" << visits << ",\"found\":" << (found ? "true" : "false")
              << ",\"cpu_s\":" << double(std::clock()) / CLOCKS_PER_SEC << "}\n";
    if (found) std::cout << "cyclic\t" << n << "\t16\t0\t" << word << '\n';
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
