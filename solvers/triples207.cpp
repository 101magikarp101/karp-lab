// Invariant unions of three full classes at 207. Input: full affine library of 13-sets.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using Row = std::array<int,13>;
using Set = std::bitset<207>;
using U = __uint128_t;
using Lifts = std::array<Set,9>;
struct Image { int base, v, t; };
std::vector<Row> bases;
std::vector<U> support;
std::vector<Image> source;
U moving;
int size(U x) { return std::popcount(uint64_t(x)) + std::popcount(uint64_t(x >> 64)); }

Set make(Image i) {
    Set s;
    for (int x : bases[i.base]) s[(x*i.v+i.t)%207] = true;
    return s;
}
Lifts expand(Image i) {
    Lifts result;
    for (int j = 0; j < 9; ++j)
        result[j] = make({i.base,i.v+69*(j/3),i.t+69*(j%3)});
    return result;
}
Set triple_closure(U m) {
    Set s;
    for (int x = 0; x < 207; ++x) if ((m >> (x%69))&1) s.set(x);
    return s;
}
bool sidon(const Set& a) {
    Set sums;
    for (auto i = a._Find_first(); i < 207; i = a._Find_next(i))
        for (auto j = i; j < 207; j = a._Find_next(j)) {
            int x = (i+j)%207;
            if (sums[x]) return false;
            sums.set(x);
        }
    return true;
}

void translation() {
    long long pairs = 0, triples = 0, disjoint = 0, valid = 0;
    for (int i = 0; i < int(bases.size()); ++i) {
        Set a = make({i,1,0});
        U p = 0;
        for (int x : bases[i]) p |= U(1) << (x%69);
        std::vector<int> near;
        for (int j = 0; j < int(support.size()); ++j)
            if (size(p | support[j]) <= 17) near.push_back(j);
        pairs += near.size();
        for (int j = 0; j < int(near.size()); ++j)
            for (int k = 0; k <= j; ++k) {
                U all = p | support[near[j]] | support[near[k]];
                if (size(all) != 17) continue;
                ++triples;
                Set block = triple_closure(all);
                auto bs = expand(source[near[j]]), cs = expand(source[near[k]]);
                for (int x = 0; x < 9; ++x) if ((a & bs[x]).none())
                    for (int y = 0; y < (j == k ? x : 9); ++y) {
                        auto& b = bs[x];
                        auto& c = cs[y];
                        if (((a|b)&c).any()) continue;
                        ++disjoint;
                        if (sidon(block ^ a ^ b ^ c)) ++valid;
                    }
            }
    }
    if (valid) throw std::runtime_error("found a short complement");
    std::cout << "translation near=" << pairs << " triples=" << triples
              << " disjoint=" << disjoint << " valid=" << valid << std::endl;
}

void multiplier() {
    Set active = triple_closure(moving);
    using Mask = std::bitset<69>;
    auto key = [](U p) { return Mask(uint64_t(p)) | (Mask(uint64_t(p>>64))<<64); };
    std::unordered_map<Mask,std::vector<int>> index;
    for (int j = 0; j < int(support.size()); ++j) {
        support[j] &= moving;
        index[key(support[j])].push_back(j);
    }
    long long near = 0, checked = 0;
    std::map<int,long long> totals;
    for (int i = 0; i < int(bases.size()); ++i) for (int h = 0; h < 3; ++h) {
        Set a = make({i,1,h});
        int fa = int((a & ~active).count());
        U p = 0;
        for (int x : bases[i]) p |= U(1) << ((x+h)%69);
        p &= moving;
        for (int j = 0; j < int(support.size()); ++j) {
            U q = support[j];
            if (size(p ^ q) > 3) continue;
            ++near;
            int f = 39 - 3*size(p|q);
            if (f < 3*fa) continue;
            Set all = triple_closure(p|q);
            for (auto& b : expand(source[j])) if ((a & b).none()) {
                int fb = int((b & ~active).count()), fc = f-fa-fb;
                if (fb < fa || fc < fb) continue;
                Set missing = all & ~(a|b);
                U r = 0;
                for (auto x = missing._Find_first(); x < 207; x = missing._Find_next(x))
                    r |= U(1) << (x%69);
                if (size(r) < 12-fc) continue;
                auto it = index.find(key(r));
                if (it == index.end()) continue;
                for (int k : it->second) for (auto& c : expand(source[k])) {
                    ++checked;
                    if ((c & active) != missing || ((a|b)&c).any()) continue;
                    ++totals[f];
                    Set first = (a<<69) | (a>>138), second = (a>>69) | (a<<138);
                    if (!((b == first && c == second) || (c == first && b == second)))
                        throw std::runtime_error("found a nontranslation triple");
                }
            }
        }
    }
    std::cout << "multiplier near=" << near << " checked=" << checked << std::endl;
    for (auto [f,count] : totals) std::cout << "fixed=" << f << " triples=" << count << '\n';
}
}

int main() {
    Row a;
    while (std::cin >> a[0]) {
        for (int i = 1; i < 13; ++i)
            if (!(std::cin >> a[i])) throw std::invalid_argument("short input");
        if (a.front()!=0 || a.back()>=207 || !std::is_sorted(a.begin(),a.end()))
            throw std::invalid_argument("invalid input");
        bases.push_back(a);
    }
    if (bases.size()!=493) throw std::invalid_argument("expected full library");
    for (int x = 0; x < 69; ++x) if (x%3) moving |= U(1)<<x;
    for (int i = 0; i < int(bases.size()); ++i) for (int v = 1; v < 69; ++v)
        if (std::gcd(v,69)==1) for (int t = 0; t < 69; ++t) {
            U p = 0;
            for (int x : bases[i]) p |= U(1)<<((v*x+t)%69);
            support.push_back(p);
            source.push_back({i,v,t});
        }
    translation();
    multiplier();
}
