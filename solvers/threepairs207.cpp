// Independent three-pair check via CRT sign coordinates. Scan blocks
// of second rows directly. No incidence lists or bit-sliced counters.
#include "paired_rows207.hpp"
#include <bit>
#include <cstdint>
#include <fstream>
#include <set>
#if defined(__AVX512VPOPCNTDQ__)
#include <immintrin.h>
#endif

namespace {
using U=std::uint64_t;
struct Cover {
    U a=0, b=0;
    int holes() const {return std::popcount(a^b);}
};
Cover code[n];
Mask cell[60];
std::vector<Cover> rows, anchor;
std::set<std::string> regions;
bool short_mode = false;

void prepare(int u) {
    // Each cell groups the choices of signs on two CRT coordinates.
    // Record the sign of the coordinate which u preserves, or the
    // relative sign if it flips both. Use both bits for a single orbit.
    for (int x=0; x<n; ++x) {
        int a=x%9, b=x%23;
        int id=12*std::min(a,9-a)+std::min(b,23-b);
        U bit=U(1)<<id;
        cell[id].set(x);
        bool single = u==91 ? !a : u==116 ? !b : !a || !b;
        bool sign = u==91 ? a>4 : u==116 ? b>11 : ((a>4)!=(b>11));
        if (single || sign) code[x].a=bit;
        if (single || !sign) code[x].b=bit;
    }
    auto encode = [](const Mask& m) {
        Cover c;
        for (auto x=m._Find_first(); x<n; x=m._Find_next(x)) {
            c.a |= code[x].a;
            c.b |= code[x].b;
        }
        return c;
    };
    auto append = [&](const Mask& m, bool normalized) {
        Cover c = encode(m);
        rows.push_back(c);
        if (normalized && !short_mode) anchor.push_back(c);
    };
    for (auto& base : bases) for (int h=0; h<n; ++h) {
        Mask m=row(base,1,h);
        if ((transform(m,u)&m).any()) continue;
        for (int w : units) if (w<w*u%n) append(transform(m,w),w==1);
    }
    if (u==116) {
        classify(u);
        std::unordered_set<Mask> seen;
        for (auto [a,b] : special) for (int t=0; t<n; t+=9)
            for (int w : units) {
                Mask m=transform(a|b,w,t);
                if (seen.insert(m).second) append(m,false);
                if (w==1 && !short_mode) anchor.push_back(encode(m));
            }
    }
    if (short_mode) {
        int period = n / std::gcd(u - 1, n);
        std::unordered_set<Mask> seen;
        for (const Mask& m : short_pairs(u, period)) {
            for (int h = 0; h < n; h += period) {
                Mask img = transform(m, 1, h);
                if (seen.insert(img).second) {
                    Cover c = encode(img);
                    if (!c.holes()) throw std::logic_error("K-invariant short pair");
                    anchor.push_back(c);
                }
            }
        }
    }
}

void save(U z) {
    Mask region;
    for (; z; z&=z-1) region |= cell[std::countr_zero(z)];
    if (region.count()!=(short_mode ? 77u : 78u)) throw std::logic_error("wrong size");
    std::string key;
    for (int w : units) {
        auto s=transform(region,w).to_string();
        if (key.empty() || s<key) key=s;
    }
    regions.insert(key);
}

long long examined=0;
void search() {
    // Hash the ordered pair of partial-cell masks. Closed cells
    // do not enter the key, but must still be disjoint.
    constexpr int size=1<<23;
    std::vector<int> head(size,-1), link;
    auto hash=[](U a, U b) {
        return (a*0xd1342543de82ef95ULL+b*0x9e3779b97f4a7c15ULL)>>(64-23);
    };
    for (auto p : rows) {
        auto bucket=hash(p.a&~p.b,p.b&~p.a);
        link.push_back(head[bucket]);
        head[bucket]=int(link.size())-1;
    }
    constexpr int width=4096;
    alignas(64) U a[width], b[width];
    for (int start=0; start<int(rows.size()); start+=width) {
        int count=std::min(width,int(rows.size())-start);
        for (int j=0; j<count; ++j) {
            a[j]=rows[start+j].a;
            b[j]=rows[start+j].b;
        }
        for (auto p : anchor) {
            int threshold=(p.holes()+1)/2;
            // In full mode choose p with the most holes; in short mode p is
            // the unique short pair. Either way one remaining pair fills at
            // least half of p's holes.
            auto check=[&](int j) {
                if ((p.a&a[j]) || (p.b&b[j])) return;
                if (!short_mode && std::popcount(a[j]^b[j])>p.holes()) return;
                U x=p.a|a[j], y=p.b|b[j];
                if (!short_mode && std::popcount(x^y)>p.holes()) return;
                ++examined;
                for (int i=head[hash(y&~x,x&~y)]; i!=-1; i=link[i]) {
                    auto q=rows[i];
                    if ((q.a&x) || (q.b&y) || (x|q.a)!=(y|q.b)) continue;
                    save(x|q.a);
                }
            };
            int j=0;
#if defined(__AVX512VPOPCNTDQ__)
            auto left=_mm512_set1_epi64(p.a), right=_mm512_set1_epi64(p.b);
            auto need=_mm512_set1_epi64(threshold);
            for (; j+8<=count; j+=8) {
                auto x=_mm512_load_si512(a+j), y=_mm512_load_si512(b+j);
                auto shared=_mm512_or_si512(_mm512_and_si512(x,right),_mm512_and_si512(y,left));
                auto hits=_mm512_cmpge_epi64_mask(_mm512_popcnt_epi64(shared),need);
                if (!hits) continue;
                hits &= _mm512_testn_epi64_mask(x,left) & _mm512_testn_epi64_mask(y,right);
                for (; hits; hits&=hits-1) check(j+std::countr_zero(unsigned(hits)));
            }
#endif
            for (; j<count; ++j)
                if (std::popcount((a[j]&p.b)|(b[j]&p.a))>=threshold) check(j);
        }
    }
}
}

int main(int argc, char** argv) {
    short_mode = argc==4 && std::string(argv[3])=="--short";
    if (argc!=3 && !short_mode) throw std::runtime_error("expected multiplier table [--short]");
    int u=std::stoi(argv[1]);
    if (u!=91 && u!=116 && u!=206) throw std::runtime_error("bad multiplier");
    Row a;
    while (std::cin>>a[0]) {
        for (int i=1; i<13; ++i)
            if (!(std::cin>>a[i])) throw std::runtime_error("short row");
        if (a[0]!=0 || a[12]>=207 || !std::is_sorted(a.begin(),a.end()))
            throw std::runtime_error("bad base");
        bases.push_back(a);
    }
    if (bases.size()!=493) throw std::runtime_error("expected full library");
    for (int i=1; i<n; ++i) if (std::gcd(i,n)==1) units.push_back(i);
    std::ifstream table(argv[2]);
    if (!table) throw std::runtime_error("missing table");
    prepare(u);
    std::cerr<<"rows="<<rows.size()<<" anchors="<<anchor.size()<<std::endl;
    search();
    std::string s;
    for (auto& r : regions)
        if (!(table>>s) || s!=r) throw std::runtime_error("different region");
    if (table>>s) throw std::runtime_error("extra region");
    std::cout<<"PASS u="<<u<<(short_mode ? " short" : "")<<" lookups="<<examined<<" regions="<<regions.size()<<'\n';
}
