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

    // Place the only successful first row in every slice of two batches
    // and in a partial batch. Vary the length of the last vector too.
    for (int pos = 0; pos < 13; ++pos) {
        std::vector<Mask> rows;
        for (int i = 0; i < 13; ++i) {
            // Every decoy misses site 52, which no later row contains.
            Mask decoy = (a ^ (Mask(1) << 52)) | (Mask(1) << i);
            rows.push_back(pos == i ? a : decoy);
        }
        for (int i = 0; i < 8 + pos; ++i) rows.push_back(b);
        rows.insert(rows.end(), {c, d, e});
        check(cover, rows, true);
        rows[pos] = (a ^ (Mask(1) << 52)) | 1;
        check(cover, rows, false);
    }

    // Put the only viable second row in the last lane of each scan
    // width, including both sides of the specialized range.
    for (int count = 17; count <= 88; ++count) {
        Mask decoy = (b ^ (Mask(1) << 1)) | x;
        std::vector<Mask> rows(count-1,decoy);
        rows.insert(rows.end(), {a,c,d,e,b});
        check(cover, rows, true);
        rows.pop_back();
        check(cover, rows, false);
    }

    // A long prefix of incompatible rows leaves only four good
    // indices, the last of which may be the largest 16-bit index.
    for (int size : {511,512,513,543,544,545,575,576,577,65535,65536,65537}) {
        for (bool rare : {false,true}) {
            cover.rare = rare;
            std::vector<Mask> rows(size-4, (b ^ 1) | (Mask(1) << 52));
            rows.insert(rows.end(), {a,b,c,d,e});
            check(cover,rows,true);
            rows.back() = c;
            check(cover,rows,false);
        }
    }

    // Check column counts by direct summation, including final vector
    // padding, saturated lanes, and the large-count fallback.
    std::mt19937_64 bits(207);
    for (int n = 4; n <= 1200; ++n) {
        std::vector<U> data(n+8,~U(0));
        U a = bits();
        int cut = std::max(1,n/4-13);
        for (int i = 0; i < n; ++i) data[i] = bits() & bits() & ~a;
        U expected = ~a & (a+1);
        if (cut <= 245) {
            for (int threshold : {cut+5,cut}) {
                for (int j = 63; j >= 0; --j) {
                    U bit = U(1) << j;
                    if (a & bit) continue;
                    int count = 0;
                    for (int i = 0; i < n; ++i) count += (data[i] & bit) != 0;
                    if (count <= threshold) expected = bit;
                }
            }
        }
        if (Cover65::rare_pivot(a,data.data(),n) != expected)
            throw std::runtime_error("wrong rare pivot");
    }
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
        bool expected = trial >= 380 || brute(rows, all);
        for (bool rare : {false,true}) {
            cover.rare = rare;
            check(cover, rows, expected);
        }
    }
    std::cout << "PASS 1019 exact-cover and 1197 pivot controls\n";
}
