// Independent check of the six-class repair table. Assign an affine
// image directly to every eight-class choice avoiding it. Search the
// complement with a plain increasing-list recursion on 103-bit rows.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>

namespace {
using Row = std::array<unsigned char,13>;
using Mask = __uint128_t;
std::vector<Row> candidates[16384];

void assign_row(const Row& r, unsigned available, int need, int keep) {
    if (!need) {
        candidates[keep].push_back(r);
        return;
    }
    while (std::popcount(available) >= need) {
        unsigned bit = available & -available;
        available ^= bit;
        assign_row(r, available, need-1, keep|bit);
    }
}

template<int need>
bool pack(const Mask* rows, int size, Mask* tmp) {
    if constexpr (need == 1) return size != 0;
    else {
        for (int i=0; i<=size-need; ++i) {
            int count = 0;
            for (int j=i+1; j<size; ++j) {
                tmp[count] = rows[j];
                count += !(rows[i] & rows[j]);
            }
            if (count >= need-1 && pack<need-1>(tmp,count,tmp+count))
                return true;
        }
        return false;
    }
}
}

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("usage: checkrepair207 word table <library");
    std::ifstream input(argv[1]), table(argv[2]);
    std::string field, word;
    for (int i=0; i<4; ++i) input >> field;
    if (!(input >> word) || word.size() != 207) throw std::runtime_error("bad word");
    unsigned label[207];
    for (int x=0; x<207; ++x) {
        auto i = std::string("0123456789ABCDEFG").find(word[x]);
        if (i > 16) throw std::runtime_error("bad label");
        label[x] = 1u << i;
    }
    for (int b=0; b<493; ++b) {
        int a[13];
        for (int& x : a)
            if (!(std::cin >> x) || x<0 || x>=207) throw std::runtime_error("bad mark");
        for (int scale=1; scale<207; ++scale) if (scale%3 && scale%23) {
            Row row;
            for (int i=0; i<13; ++i) row[i] = (a[i]*scale)%207;
            for (int h=0; h<207; ++h) {
                unsigned free = 16383;
                for (auto& x : row) {
                    if (++x == 207) x=0;
                    free &= ~label[x];
                }
                if (std::popcount(free) >= 8) assign_row(row,free,8,0);
            }
        }
    }
    if (std::cin >> field) throw std::runtime_error("extra data");
    int cases = 0;
    for (int release=0; release<16384; ++release) {
        int keep = release ^ 16383;
        if (std::popcount(unsigned(keep)) != 8) continue;
        auto& list = candidates[keep];
        int id, maximum;
        std::size_t count;
        if (!(table >> id >> count >> maximum) || id != release ||
            count != list.size() || maximum != 6)
            throw std::runtime_error("table mismatch");
        Mask bit[207]{};
        int m = 0;
        for (int i=0; i<207; ++i) if (!(label[i] & keep)) {
            if (m >= 103) throw std::runtime_error("too many sites");
            bit[i] = Mask(1) << m++;
        }
        if (m != 103) throw std::runtime_error("missing sites");
        std::vector<Mask> rows, tmp(6*count);
        for (auto& row : list) {
            Mask mask = 0;
            for (int x : row) mask |= bit[x];
            rows.push_back(mask);
        }
        if (pack<7>(rows.data(),count,tmp.data()))
            throw std::runtime_error("seven disjoint rows");
        ++cases;
    }
    if (cases != 3003 || table >> field) throw std::runtime_error("wrong case count");
    std::cout << "PASS 3003 cases, no seven disjoint rows\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
