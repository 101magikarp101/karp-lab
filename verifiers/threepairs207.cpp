// Three pairs of Sidon classes. Each pair is invariant under u,
// and we require the combined region to be invariant under all four
// multipliers. Input is the complete 493-row library.
#include "paired_rows207.hpp"
#include <ctime>
#include <bit>
#include <cstdint>
#include <map>
#include <set>
#include <random>
namespace {
using U=std::uint64_t;
struct Pair {
    U l=0,r=0;
    U cut() const {return l^r;}
    int size() const {return std::popcount(cut());}
    bool overlaps(const Pair& b) const {return (l&b.l) || (r&b.r);}
    Pair join(const Pair& b) const {return {l|b.l,r|b.r};}
};
constexpr int W=1024;
U index_bits[120][W];
U keep[W];
// Sum the indicator bits in each lane. Each pair of inputs and the
// low bit seen so far produce an updated low bit and a carry.
template<int N>
inline __attribute__((always_inline)) void reduce(const U* in, U* bits) {
    U low=0, carries[N/2+1];
    for (int i=0; i<N/2; ++i) {
        U a=in[2*i], b=in[2*i+1];
        carries[i]=(a&b)|((a^b)&low);
        low^=a^b;
    }
    if (N%2) {
        carries[N/2]=low & in[N-1];
        low ^= in[N-1];
    }
    bits[0]=low;
    if constexpr (N>1) reduce<(N+1)/2>(carries,bits+1);
}
template<int N>
void majority(U** selected) {
    constexpr int t=(N+1)/2;
    for (int j=0;j<W;++j) {
        U b[6]{}, sum=0, input[N];
        for (int i=0;i<N;++i) input[i]=selected[i][j];
        reduce<N>(input,b);
        for (int k=0;k<5;++k) {
            if ((t-1)>>k & 1) sum &= b[k];
            else sum |= b[k];
        }
        keep[j]=sum;
    }
}
using Func=void(*)(U**);
Func funcs[]={nullptr,majority<1>,majority<3>,majority<5>,majority<7>,majority<9>,majority<11>,majority<13>,majority<15>,majority<17>};
std::vector<Pair> all, norm;
bool short_pair=false;

List cells;
U left[n],right[n];
Pair encode(Set s) {
    Pair a;
    for (auto x=s._Find_first();x<n;x=s._Find_next(x)) {
        a.l|=left[x]; a.r|=right[x];
    }
    return a;
}
void setup() {
    Set seen;
    for (int i=0;i<n;++i) if (!seen[i]) {
        Set m;
        for (int k : {1,91,116,206}) {
            int x=k*i%n;
            m.set(x);
        }
        Set a;
        a.set(i).set(i*u%n);
        U bit=U(1)<<cells.size();
        for (int x=0;x<n;++x) if (m[x]) {
            if (a[x]) left[x]=bit;
            if (!a[x] || a==m) right[x]=bit;
        }
        seen|=m; cells.push_back(m);
    }
    if (cells.size()!=60) throw std::runtime_error("bad orbit count");
    if (u==116) {
        full_pairs();
        for (auto s : special) {
            auto p=encode(s);
            all.push_back(p);
            bool least=true;
            for (int k=2;k<n && least;++k) if (std::gcd(k,n)==1) {
                Set m;
                for (auto x=s._Find_first();x<n;x=s._Find_next(x)) m.set(x*k%n);
                auto q=encode(m);
                if (std::pair{q.l,q.r}<std::pair{p.l,p.r}) least=false;
            }
            if (least) norm.push_back(p);
        }
    }
    for (int k=1;k<n;++k) if (std::gcd(k,n)==1 && k<k*u%n)
        for (auto& a : library) for (int h=0;h<n;++h) {
            Set m;
            for (int x : a) {
                int y=(x*k+h)%n;
                m.set(y).set(y*u%n);
            }
            if (m.count()!=26) continue;
            Pair p=encode(m);
            all.push_back(p);
            if (k==1) norm.push_back(p);
        }
}
// For a 77-site region normalize the short pair instead. Scale its
// full class to a translated base and complete its partner by sums.
void short_anchors() {
    norm.clear();
    Family seen;
    for (const Row& r : library) for (int h=0; h<n; ++h) {
        Set a=translate(r,h), req=missing(a);
        if (req.count()>12) continue;
        Candidate b;
        if (!b.insert(req)) throw std::runtime_error("bad required orbit");
        List partners;
        pad(a|req,b,12-int(req.count()),0,partners);
        for (auto& s : partners) {
            Set m=a|s;
            if (seen.insert(m).second) norm.push_back(encode(m));
        }
    }
}

constexpr int H=1<<23;
int heads[H];
int bucket(U v) {return (v*0x9e3779b97f4a7c15ULL)>>(64-23);}
std::vector<int> chain;
std::unordered_set<U> found;
long long candidates,queries,hits;
// In each cell the remaining row must contribute precisely the
// missing halves. Disjointness plus the XOR condition suffices.
void match(Pair a,Pair b) {
    ++candidates;
    if (a.overlaps(b) || (!short_pair && b.size()>a.size())) return;
    Pair ab=a.join(b);
    U need=ab.cut();
    if (!short_pair && std::popcount(need)>a.size()) return;
    ++queries;
    for (int j=heads[bucket(need)]; j!=-1; j=chain[j]) {
        Pair c=all[j];
        if (c.cut()==need && !ab.overlaps(c)) {
            ++hits; found.insert(ab.l|c.l);
        }
    }
}
void search() {
    std::fill_n(heads,H,-1);
    chain.resize(all.size());
    for (int i=0;i<int(all.size());++i) {
        int b=bucket(all[i].cut());
        chain[i]=heads[b]; heads[b]=i;
    }
    for (int start=0;start<int(all.size());start+=64*W) {
        for (auto& column : index_bits) std::fill_n(column,W,0);
        for (int j=start;j<std::min(start+64*W,int(all.size()));++j) {
            Pair b=all[j];
            int wi=(j-start)/64;
            U bit=U(1)<<(j%64);
            for (U x=b.cut();x;x&=x-1) {
                int id=std::countr_zero(x);
                index_bits[2*id+((b.l>>id)&1)][wi]|=bit;
            }
        }
        // Normalize the short pair if present, otherwise choose
        // a pair with most partial cells. For each such
        // cell one of the other two rows supplies the opposite half.
        // Drop the last cell if their number is even. One other row
        // must supply a strict majority of this odd list.
        for (Pair a : norm) {
            U* sel[18];
            int count=0;
            for (U x=a.cut();x;x&=x-1) {
                int id=std::countr_zero(x);
                sel[count++]=index_bits[2*id+((a.r>>id)&1)];
            }
            if (!count || count>17) throw std::runtime_error("cut size");
            funcs[(count+1)/2](sel);
            for (int j=0;j<W;++j)
                for (U x=keep[j];x;x&=x-1)
                    match(a,all[start+j*64+std::countr_zero(x)]);
        }
        if (!start || (start/(W*64))%10==9) std::cerr<<"start="<<start<<" candidates="<<candidates<<" queries="<<queries<<" hits="<<hits<<" sec="<<double(clock())/CLOCKS_PER_SEC<<std::endl;
    }
}
void test() {
    std::mt19937_64 rng(207);
    U* columns[17];
    for (int i=0; i<17; ++i) {
        columns[i]=index_bits[i];
        for (U& x : index_bits[i]) x=rng();
    }
    for (int k=1; k<=17; k+=2) {
        funcs[(k+1)/2](columns);
        for (int j=0; j<W; ++j) for (int x=0; x<64; ++x) {
            int count=0;
            for (int i=0; i<k; ++i) count+=(columns[i][j]>>x)&1;
            if (((keep[j]>>x)&1)!=unsigned(2*count>k))
                throw std::runtime_error("majority mismatch");
        }
    }
    // Include every row as an anchor and compare against plain
    // unordered triples. Each half can be absent or present.
    while (all.size()<260) {
        Pair p{rng()&255,rng()&255};
        if (p.cut()) all.push_back(p);
    }
    norm=all;
    std::unordered_set<U> expected;
    for (std::size_t i=0; i<all.size(); ++i)
        for (std::size_t j=0; j<i; ++j) {
            if (all[i].overlaps(all[j])) continue;
            Pair p=all[i].join(all[j]);
            for (std::size_t k=0; k<j; ++k) {
                if (p.overlaps(all[k])) continue;
                Pair q=p.join(all[k]);
                if (q.l==q.r) expected.insert(q.l);
            }
        }
    search();
    if (expected.empty() || expected!=found) throw std::runtime_error("triple mismatch");
    std::cerr<<"PASS 589824 majority controls and "<<found.size()<<" triple supports\n";
}

}
int main(int argc,char** argv) {
    short_pair = argc==3 && std::string(argv[2])=="--short";
    if (argc!=2 && !short_pair) throw std::runtime_error("expected multiplier [--short] or --test");
    if (std::string(argv[1])=="--test") {
        test();
        return 0;
    }
    int v=std::stoi(argv[1]);
    if (v!=91 && v!=116 && v!=206) throw std::runtime_error("bad multiplier");
    Row r;
    while (std::cin >> r[0]) {
        for (int i=1;i<13;++i)
            if (!(std::cin>>r[i])) throw std::runtime_error("bad row");
        Candidate c;
        for (int x : r) if (x<0 || x>=n || c.marks[x] || !c.insert(x))
            throw std::runtime_error("bad base");
        library.push_back(r);
    }
    if (library.size()!=493) throw std::runtime_error("expected full library");
    init(v);
    setup();
    if (short_pair) short_anchors();
    std::map<int,int> counts;
    for (auto a:norm) ++counts[a.size()];
    std::cerr<<"rows="<<all.size()<<" norm="<<norm.size()<<" sec="<<double(clock())/CLOCKS_PER_SEC;
    for (auto [k,c] : counts) std::cerr<<" "<<k<<":"<<c;
    std::cerr<<std::endl;
    search();
    std::cerr<<"found="<<found.size()<<" candidates="<<candidates<<" queries="<<queries<<" hits="<<hits<<" sec="<<double(clock())/CLOCKS_PER_SEC<<std::endl;
    std::set<std::string> out;
    for (auto z : found) {
        Set m;
        for (U x=z;x;x&=x-1) m|=cells[std::countr_zero(x)];
        if (m.count()!=(short_pair?77:78)) throw std::runtime_error("bad combined row");
        std::string key;
        for (int k=1; k<n; ++k) if (std::gcd(k,n)==1) {
            Set image;
            for (auto x=m._Find_first(); x<n; x=m._Find_next(x)) image.set(x*k%n);
            if (key.empty() || key>image.to_string()) key=image.to_string();
        }
        out.insert(key);
    }
    for (const auto& key : out) std::cout<<key<<'\n';
    std::cerr<<"distinct supports="<<out.size()<<'\n';
}
