// Test the 65-site solver against an uncompressed exact-cover search.
// Compile once normally and once with COVER65_SCALAR to exercise the fallback.
#include "../solvers/cover65.hpp"
#include <algorithm>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>

using Mask = __uint128_t;
using U = std::uint64_t;
constexpr Mask all = (Mask(1) << 65) - 1;
constexpr Mask pivot = Mask(1) << 64;

bool brute(const std::vector<Mask>& rows, Mask remaining) {
    if (!remaining) return true;
    Mask next = remaining & -remaining;
    for (Mask m : rows)
        if ((m & next) && !(m & ~remaining) && brute(rows, remaining ^ m)) return true;
    return false;
}

void check(Cover65& cover, const std::vector<Mask>& rows, bool expected) {
    cover.first.clear();
    cover.pool.clear();
    for (Mask m : rows)
        (m & pivot ? cover.first : cover.pool).push_back(U(m));
    if (cover.solve() != expected) throw std::runtime_error("wrong cover decision");
    if (!expected) return;
    Mask used = 0;
    for (int i = 0; i < 5; ++i) {
        Mask m = cover.answer[i] | (i == 0 ? pivot : 0);
        if ((used & m) || std::find(rows.begin(), rows.end(), m) == rows.end())
            throw std::runtime_error("overlapping or missing support");
        used |= m;
    }
    if (used != all) throw std::runtime_error("incomplete witness");
}

int main() {
    std::mt19937_64 random(208);
    Cover65 cover;
    std::array<int, 65> indices;
    std::iota(indices.begin(), indices.end(), 0);
    auto row = [&](int start) {
        Mask m = 0;
        for (int i = start; i < start + 13; ++i) m |= Mask(1) << indices[i];
        return m;
    };

    // The union of the four final candidates covers all remaining sites,
    // but they share a common bit. This must fail the three-row test.
    Mask a = row(52), b = row(0), c = row(13), d = row(26), e = row(39);
    Mask x = Mask(1) << 13;
    Mask y = Mask(1) << 26;
    Mask z = Mask(1) << 39;
    check(cover, {a, b, c, (d ^ y) | x, (e ^ z) | x, (c ^ (6 * x)) | y | z}, false);
    if (!cover.union_hits) throw std::runtime_error("union test was not reached");

    for (int trial = 0; trial < 400; ++trial) {
        std::vector<Mask> rows;
        int size = trial < 380 ? int(random() % 120) : 5000 + trial;
        for (int i = 0; i < size; ++i) {
            std::shuffle(indices.begin(), indices.end(), random);
            rows.push_back(row(0));
        }
        if (trial % 2 == 0 || trial >= 380) {
            for (int j = 0; j < 65; j += 13) rows.push_back(row(j));
            std::shuffle(rows.begin(), rows.end(), random);
        }
        check(cover, rows, trial >= 380 || brute(rows, all));
    }
    std::cout << "PASS 401 exact-cover controls on 65 sites\n";
}
