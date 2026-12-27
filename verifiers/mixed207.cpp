// Enumerate the two halves of each Klein four-group orbit. Generate
// every pair at its actual location and match by incomplete orbits.
#include "paired_rows207.hpp"
#include <bit>
#include <cstdint>
#include <fstream>
#include <map>
#ifdef __AVX512F__
#include <immintrin.h>
#endif

namespace {
using U = std::uint64_t;
std::map<std::string,int> result;
int which[n];
List cells;

void partition() {
    Set seen;
    for (int i=0; i<n; ++i) if (!seen[i]) {
        Set group;
        for (int s : {1,91,116,206}) {
            int x = s*i%n;
            group.set(x);
            which[x] = cells.size();
        }
        cells.push_back(group);
        seen |= group;
    }
    if (cells.size()!=60) throw std::runtime_error("orbit count");
}

struct Parts {
    U left=0, right=0;
    U partial() const { return left ^ right; }
};

void collect(int flag, bool short_pair) {
    // A cell comprises one or two orbits under u. For one orbit,
    // occupancy sets both flags. For two, use one flag per orbit.
    U left[n]{}, right[n]{};
    for (int i=0; i<60; ++i) {
        int x = cells[i]._Find_first();
        Set first;
        first.set(x).set(u*x%n);
        for (int y=0; y<n; ++y) if (cells[i][y]) {
            if (first[y]) left[y] = U(1)<<i;
            if (!first[y] || first==cells[i]) right[y] = U(1)<<i;
        }
    }
    std::vector<Parts> rows;
    auto project = [&](Set both) {
        Parts p;
        for (auto x=both._Find_first(); x<n; x=both._Find_next(x)) {
            p.left |= left[x];
            p.right |= right[x];
        }
        if (!p.partial()) throw std::runtime_error("single full pair");
        return p;
    };
    auto append = [&](Set both) {
        rows.push_back(project(both));
    };
    if (u==116) for (const auto& s : special) append(s);
    for (auto& base : library)
        for (int k=1; k<n; ++k) if (std::gcd(k,n)==1 && k<u*k%n)
            for (int h=0; h<n; ++h) {
                Set both;
                for (int x : base) {
                    int y = (k*x+h)%n;
                    both.set(y).set(u*y%n);
                }
                if (both.count()==26) append(both);
            }
    std::sort(rows.begin(),rows.end(),[](auto a,auto b){return a.partial()<b.partial();});
    std::unordered_set<U> supports;
    auto match = [&](Parts a, auto it) {
        while (it!=rows.end() && it->partial()==a.partial()) {
            Parts b=*it++;
            if (!(a.left&b.left) && !(a.right&b.right)) supports.insert(a.left|b.left);
        }
    };
    if (short_pair) {
        // Normalize the 13-set in the short pair by scaling. Its
        // partner contains every missing mate and whole extra orbits.
        for (auto& base : library) for (int h=0; h<n; ++h) {
            Set a=translate(base,h), forced=missing(a);
            if (forced.count()>12) continue;
            Candidate b;
            if (!b.insert(forced)) throw std::logic_error("bad forced set");
            List partners;
            pad(a|forced,b,12-int(forced.count()),0,partners);
            for (auto& s : partners) {
                Parts z=project(a|s);
                auto it=std::lower_bound(rows.begin(),rows.end(),z,
                         [](auto x, auto y){return x.partial()<y.partial();});
                match(z,it);
            }
        }
    } else {
        for (auto it=rows.begin(); it!=rows.end(); ++it) match(*it,it+1);
    }
    std::cerr << "u=" << u << " pairs=" << rows.size() << " supports=" << supports.size() << '\n';
    while (!supports.empty()) {
        U z = *supports.begin();
        std::string key;
        for (int k=1; k<n; ++k) if (std::gcd(k,n)==1) {
            U scaled = 0;
            Set image;
            for (U m=z; m; m&=m-1) {
                auto x = cells[std::countr_zero(m)]._Find_first();
                int i = which[x*k%n];
                scaled |= U(1)<<i;
                image |= cells[i];
            }
            if (image.count()!=(short_pair?51:52)) throw std::runtime_error("unexpected size");
            supports.erase(scaled);
            std::string s=image.to_string();
            if (key.empty() || s<key) key=s;
        }
        result[key] |= flag;
    }
}

// Choose the full member of the short pair first, then place
// exceptional unions until the remaining fixed points fit.
long long attempts;
void place(const Set& used, const Set& forced, const List& exceptional, int start) {
    Set required = forced | (fixed & ~used);
    if (required.count()<=12) {
        ++attempts;
        Candidate b;
        if (b.insert(required)) {
            List out;
            pad(used|required,b,12-int(required.count()),0,out);
            if (!out.empty()) throw std::runtime_error("short pair possible");
        }
    }
    if ((fixed & ~used).count()<8) return;
    for (int i=start; i<int(exceptional.size()); ++i) {
        const auto& m = exceptional[i];
        if ((used&m).none()) place(used|m,forced,exceptional,i+1);
    }
}

void check_complement(Set region) {
    List exceptional;
    if (u==116) for (auto& s : special) if ((s&region).none()) exceptional.push_back(s);
    attempts=0;
    for (auto& base : library) for (int h=0; h<n; ++h) {
        Set a=translate(base,h), b=missing(a);
        if (b.count()>12) continue;
        for (int k=1; k<n; ++k) if (std::gcd(k,n)==1) {
            Set full;
            for (int x : base) full.set((x+h)*k%n);
            if ((full&region).any()) continue;
            Set forced;
            for (auto x=b._Find_first(); x<n; x=b._Find_next(x)) forced.set(x*k%n);
            place(region|full,forced,exceptional,0);
        }
    }
    std::cerr << "u=" << u << " required sets tested=" << attempts << '\n';
}
// Search all six pairs independently. Choose an initial site fixed
// by the induced action of 91 on opposite pairs. Test one of each
// two first rows exchanged by that action. The remaining 65 sites
// use a distinguished site and a 64-bit mask on the others.
using Bits = __uint128_t;
int filter_rows(const U* src, int count, U* dest, U used) {
    int i=0, length=0;
#ifdef __AVX512F__
    auto v=_mm512_set1_epi64(used);
    for (; i+8<=count; i+=8) {
        auto r=_mm512_loadu_si512(src+i);
        auto ok=_mm512_testn_epi64_mask(v,r);
        _mm512_storeu_si512(dest+length,_mm512_maskz_compress_epi64(ok,r));
        length += std::popcount(unsigned(ok));
    }
#endif
    for (; i<count; ++i) {
        dest[length]=src[i];
        length += !(used&src[i]);
    }
    return length;
}

void six(Set core) {
    Bits bit[n]{}, image[n]{}, free=0, pivot=0;
    for (int x=1; x<=103; ++x) if (!core[x]) {
        bit[x]=bit[n-x]=Bits(1)<<x;
        free |= bit[x];
        if (x%9==0) pivot=bit[x];
    }
    if (!pivot) throw std::runtime_error("no fixed pivot");
    for (int i=1; i<n; ++i) image[i]=bit[(91*i)%n];
    std::vector<Bits> first, pool;
    for (int k=1; k<=103; ++k) if (std::gcd(k,n)==1)
        for (const auto& a : library) for (int h=0; h<n; ++h) {
            Bits m=0, mate=0;
            for (int x : a) {
                int y=(k*x+h)%n;
                m |= bit[y];
                mate |= image[y];
            }
            if (std::popcount(U(m))+std::popcount(U(m>>64))!=13) continue;
            if (!(m&pivot)) pool.push_back(m);
            else if (m<=mate) first.push_back(m);
        }

    std::cerr << "first=" << first.size() << " remaining=" << pool.size() << std::endl;
    std::vector<U> a, b, c(pool.size()), d(pool.size());
    long long tails=0;
    for (auto m : first) {
        Bits left=free^m;
        U code[104]{};
        int p=0;
        Bits special_bit=0;
        for (int x=1; x<=103; ++x) if (left&bit[x]) {
            if (p==64) special_bit=bit[x];
            else code[x]=U(1)<<p++;
        }
        if (!special_bit) throw std::logic_error("wrong tail");
        a.clear();
        b.clear();
        for (auto r : pool) if (!(r&m)) {
            U z=0;
            for (int h : {0,64})
                for (U y=r>>h; y; y&=y-1) z |= code[h+std::countr_zero(y)];
            (r&special_bit ? a : b).push_back(z);
        }
        tails += a.size()+b.size();
        for (auto x : a) {
            U q=~x & (x+1);
            int size=filter_rows(b.data(),b.size(),c.data(),x);
            for (int i=0; i<size; ++i) if (c[i]&q) {
                int t=filter_rows(c.data(),size,d.data(),c[i]);
                if (t<3) continue;
                for (int j=0; j<t-2; ++j)
                    for (int k=j+1; k<t-1; ++k) if (!(d[j]&d[k]))
                        for (int l=k+1; l<t; ++l)
                            if (!((d[j]|d[k])&d[l]))
                                throw std::runtime_error("six-pair cover");
            }
        }
    }
    std::cerr << "remaining candidates=" << tails << " no cover\n";
}
}

int main(int argc, char** argv) {
    bool short_pair = argc==3 && std::string(argv[2])=="--short";
    if (argc!=2 && !short_pair) throw std::runtime_error("expected table path [--short]");
    Row r;
    while (std::cin >> r[0]) {
        for (int i=1; i<13; ++i)
            if (!(std::cin >> r[i])) throw std::runtime_error("bad row");
        Candidate c;
        for (int x : r) if (x<0 || x>=n || c.marks[x] || !c.insert(x))
            throw std::runtime_error("bad input");
        library.push_back(r);
    }
    if (library.size()!=493) throw std::runtime_error("expected full library");
    partition();
    int small=0;
    for (auto& r : library) for (int t=0; t<n; ++t) {
        Set a=translate(r,t), hull=cells[0];
        for (const auto& cell : cells) if ((cell&a).any()) hull |= cell;
        if (hull.count()>25) continue;
        ++small;
        Candidate b;
        if (hull.count()!=25 || b.insert(hull & ~a))
            throw std::runtime_error("possible short pair");
    }
    std::cerr << "25-site closures=" << small << '\n';
    int flag=1;
    for (int v : {91,116,206}) {
        init(v);
        full_pairs();
        collect(flag,short_pair);
        flag *= 2;
    }
    std::ifstream table(argv[1]);
    std::string key;
    int type;
    for (auto& [s,t] : result) {
        if (!(table>>type>>key) || s!=key || t!=type)
            throw std::runtime_error("table mismatch");
        if (t==7) continue;
        if (short_pair) {
            Set core(s);
            for (auto [v,mask] : {std::pair{91,1},std::pair{116,2},std::pair{206,4}}) {
                if (t&mask) continue;
                init(v);
                auto count=(fixed & ~core).count();
                if (v==206) six(core);
                else if (!count || (v==116 && count%8==0))
                    throw std::runtime_error("possible fixed-site coverage");
            }
            continue;
        }
        if (t!=4) throw std::runtime_error("unknown type");
        for (int v : {91,116}) {
            init(v);
            check_complement(Set(s));
        }
    }
    if (result.empty() || table>>key) throw std::runtime_error("bad table length");
    std::cout << "PASS " << result.size() << " regions, no exceptional completion\n";
}
