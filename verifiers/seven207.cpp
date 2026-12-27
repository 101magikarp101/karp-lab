// Check whether seven retained images under 55 can be supplemented
// with eight disjoint 13-sets. Generate allowed translations directly.
// Enumerate two rows by filtering the original supports, then test a
// six-clique on the remaining rows via word intersections.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>
#if defined(__AVX512F__) && !defined(SEVEN_SCALAR)
#include <immintrin.h>
#endif

namespace {
using Word = std::uint64_t;
using Sites = std::bitset<207>;
using Row = std::array<int,13>;
std::vector<Row> bases;
struct List {
    int size = 0;
    Word lo[8200]{}, hi[8200]{};
    void push(Word l, Word h) {
        if (size >= 8192) throw std::runtime_error("large list");
        lo[size] = l;
        hi[size++] = h;
    }

    unsigned compatible(int i, int j) const {
#if defined(__AVX512F__) && !defined(SEVEN_SCALAR)
        auto l = _mm512_loadu_si512(lo+j);
        auto h = _mm512_loadu_si512(hi+j);
        auto left = _mm512_testn_epi64_mask(l,_mm512_set1_epi64(lo[i]));
        return _mm512_mask_testn_epi64_mask(left,h,_mm512_set1_epi64(hi[i]));
#else
        unsigned result = 0;
        for (int k = 0; k < 8; ++k)
            if (!(lo[i]&lo[j+k]) && !(hi[i]&hi[j+k])) result |= 1u<<k;
        return result;
#endif
    }

    void later(int i, List& output) const {
        output.size = 0;
        int j = i+1;
#if defined(__AVX512F__) && !defined(SEVEN_SCALAR)
        for (; j+8<=size; j+=8) {
            auto m = compatible(i,j);
            _mm512_storeu_si512(output.lo+output.size,
                _mm512_maskz_compress_epi64(m,_mm512_loadu_si512(lo+j)));
            _mm512_storeu_si512(output.hi+output.size,
                _mm512_maskz_compress_epi64(m,_mm512_loadu_si512(hi+j)));
            output.size += std::popcount(m);
        }
#endif
        for (; j<size; ++j)
            if (!(lo[i]&lo[j]) && !(hi[i]&hi[j])) output.push(lo[j],hi[j]);
    }
};
List all, after_one, after_two;

template<int W> struct Bits {
    Word w[W];
    int count() const {
        int n=0;
        for (Word x : w) n += std::popcount(x);
        return n;
    }
};

template<int W>
bool clique(Bits<W>* graph, Bits<W> set, int need) {
    int n = set.count();
    if (n<need) return false;
    if (need==1) return true;
    for (int k=0; k<W; ++k) {
        while (set.w[k]) {
            if (n--<need) return false;
            int j = 64*k + std::countr_zero(set.w[k]);
            set.w[k] &= set.w[k]-1;
            Bits<W> next;
            for (int w=0; w<W; ++w) next.w[w] = set.w[w] & graph[j].w[w];
            if (clique(graph,next,need-1)) return true;
        }
    }
    return false;
}

template<int W>
bool six(const List& r) {
    Bits<W> graph[64*W];
    // In descending order all later neighborhoods are already known.
    for (int i=r.size-1; i>=0; --i) {
        auto& g = graph[i];
        for (int k=0; k<W; ++k) {
            Word mask = 0;
            if (64*k+63>i && 64*k<r.size)
                for (int j=0; j<64; j+=8)
                    mask |= Word(r.compatible(i,64*k+j)) << j;
            if (k==i/64) mask &= (~Word(1))<<(i%64);
            if (64*k<r.size && 64*k+64>r.size)
                mask &= (Word(1)<<(r.size%64))-1;
            g.w[k] = mask;
        }
        if (clique(graph,g,5)) return true;
    }
    return false;
}
bool eight() {
    for (int i=0; i+8<=all.size; ++i) {
        all.later(i,after_one);
        for (int j=0; j+7<=after_one.size; ++j) {
            after_one.later(j,after_two);
            int n=after_two.size;
            if (n<6) continue;
            if (n>512) throw std::runtime_error("large neighborhood");
            if (n<=64 ? six<1>(after_two) : n<=128 ? six<2>(after_two)
              : n<=192 ? six<3>(after_two) : n<=256 ? six<4>(after_two)
              : six<8>(after_two)) return true;
        }
    }
    return false;
}

void candidates(Sites free) {
    Sites shift[207];
    int pos[207], index=0;
    for (int i=0; i<207; ++i) {
        shift[i] = (free>>i) | (free<<(207-i));
        if (free[i]) pos[i] = index++;
    }
    if (index != 116) throw std::runtime_error("bad anchor");
    all.size=0;
    for (auto& a : bases) for (int v=1; v<207; ++v) if (std::gcd(v,207)==1) {
        Sites valid;
        valid.set();
        for (int x : a) valid &= shift[(x*v)%207];
        for (auto t=valid._Find_first(); t<207; t=valid._Find_next(t)) {
            Word w[2]{};
            for (int x : a) {
                int i=pos[(v*x+t)%207];
                w[i/64] |= Word(1)<<(i%64);
            }
            all.push(w[0],w[1]);
        }
    }
}
}

int main(int argc, char** argv) {
    if (argc==2 && std::string(argv[1])=="--test") {
        // Plant eight disjoint rows across word boundaries. The remaining
        // rows all hit the first two sites. There are five
        // disjoint rows from the sample after dropping groups 2 and 3.
        std::mt19937 rng(711);
        for (int n : {8, 17, 64, 72, 105, 150, 201, 260, 374, 502}) {
            std::vector<std::pair<Word,Word>> sample;
            for (int i=0; i<7; ++i) {
                Word w[2]{};
                for (int j=0; j<13; ++j) {
                    int x=i+8*j;
                    w[x/64]|=Word(1)<<(x%64);
                }
                sample.emplace_back(w[0],w[1]);
            }
            while (int(sample.size())<n-1) sample.emplace_back(3,0);
            for (int pass=0; pass<2; ++pass) {
                all.size=0;
                // Force the first two positions to be singletons so
                // that the six-clique search sees the full tail.
                all.push(0,Word(1)<<51);
                all.push(0,Word(1)<<50);
                std::shuffle(sample.begin(),sample.end(),rng);
                for (int i=0; i<n-1; ++i) {
                    auto [l,h]=sample[i];
                    if (l&12) continue;
                    all.push(l,h);
                }
                if (pass) all.push(Word(1)<<7,0);
                if (eight()!=bool(pass)) throw std::logic_error("wrong packing decision");
            }
        }
        std::cout << "PASS 20 packing controls\n";
        return 0;
    }
    if (argc!=4) throw std::invalid_argument("expected base shift omissions");
    int b=std::stoi(argv[1]), h=std::stoi(argv[2]);
    unsigned mask=std::stoul(argv[3]);
    Row a;
    while (std::cin>>a[0]) {
        for (int i=1; i<13; ++i)
            if (!(std::cin>>a[i])) throw std::runtime_error("bad library");
        bases.push_back(a);
    }
    if (bases.size()!=493) throw std::runtime_error("incomplete library");
    Sites free;
    free.set();
    int u=1;
    for (int j=0; j<11; ++j) {
        if (!(mask & (1u<<j)))
            for (int x : bases.at(b)) free.reset((x+h)*u%207);
        u = 55*u%207;
    }
    candidates(free);
    bool found = eight();
    std::cout << b << ' ' << h << ' ' << mask << ' ' << all.size << ' ' << found << std::endl;
    return found ? 2 : 0;
}
