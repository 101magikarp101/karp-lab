// Construct colourings by covering a quotient of the uncoloured sites.
// No conclusion can be drawn from a failed search.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif

namespace {
using U = std::uint64_t;
using Mask = __uint128_t;
using Vec = std::vector<U>;
struct Lift { int b; std::uint16_t scale,offset; };
struct Library {
    std::vector<std::vector<int>> bases;
    std::vector<Mask> masks;
    std::vector<Lift> lifts;
    int k=0;
};
Library libs[2];
int n,period,group,basecol,orbits=0,q[256]{};
std::string word;
U steps=0,limit,comparisons=0,lookups=0;
std::mt19937_64 rng;
constexpr char alphabet[]="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";

int mirror(int x){return (1-n%2+n-x)%n;}
U pack(U x,U keep) {
#ifdef __BMI2__
    return _pext_u64(x,keep);
#else
    U out=0;
    for(int j=0;keep;++j,keep&=keep-1)
        out|=U(!!(x&(keep&-keep)))<<j;
    return out;
#endif
}
U compress(Mask x,Mask left){
    U out=pack(U(x),U(left));
    if(U(left>>64)) out|=pack(x>>64,left>>64)<<std::popcount(U(left));
    return out;
}
void prepare(const std::string& source){
    std::fill_n(q,256,-1);
    if(period) {
        if(n%period) throw std::runtime_error("period does not divide n");
        group=n/period;
        basecol=0;
        word.assign(n,'.');
        orbits=period;
        for(int i=0;i<n;++i)q[i]=i%period;
    } else {
        word=source;
        if(word.size()!=unsigned(n)) throw std::runtime_error("core size");
        group=2;
        basecol=0;
        for(int i=0;i<n;++i){
            if(word[i]!='.'){
                if(word[i]<'0' || word[i]>'9') throw std::runtime_error("invalid label");
                basecol=std::max(basecol,word[i]-'0'+1);
                continue;
            }
            int j=mirror(i);
            if(word[j]!='.' || i==j) throw std::runtime_error("broken orbit");
            if(j>i) q[i]=q[j]=orbits++;
        }
    }
    if(orbits<1 || orbits>127) throw std::runtime_error("quotient size");
}
void read(Library& l,const char* path,int size,int cap) {
    l.k=size;
    std::ifstream f(path);
    if(!f) throw std::runtime_error("missing library");
    for(std::string line;std::getline(f,line);){
        std::istringstream in(line);
        auto &row=l.bases.emplace_back();
        for(int x;in>>x;){
            if(x<0 || x>=n) throw std::runtime_error("mark range");
            row.push_back(x);
        }
        if(int(row.size())!=size) throw std::runtime_error("wrong row size");
        if(cap && int(l.bases.size())>=cap) break;
    }
    // Translating by one period or applying the reflection merely
    // permutes colours, so take just one representative.
    const int shifts=period ? period:n;
    Mask slot[512]{};
    for(int i=0;i<2*n;++i) slot[i]=Mask(1)<<(q[i%n]<0 ? 127:q[i%n]);
    for(int u=1;u<(period ? n:(n+1)/2);++u) if(std::gcd(u,n)==1){
        for(int b=0;b<int(l.bases.size());++b){
            int p[32]{};
            for(int j=0;j<size;++j) p[j]=l.bases[b][j]*u%n;
            for(int t=0;t<shifts;++t){
                Mask m=Mask(1)<<127;
                int j=0;
                for(;j<size;++j){
                    Mask z=slot[p[j]+t];
                    if(m&z)break;
                    m|=z;
                }
                if(j==size) {
                    l.masks.push_back(m^(Mask(1)<<127));
                    l.lifts.push_back({b,std::uint16_t(u),std::uint16_t(t)});
                }
            }
        }
    }
}
void put(int t,int i){
    const auto &l=libs[t];
    auto [b,u,h]=l.lifts.at(i);
    for(int a:l.bases[b]){
        int v=(a*u+h)%n;
        for(int j=0;j<group;++j){
            int z=period ? (v+j*period)%n:(j ? mirror(v):v);
            if(word.at(z)!='.') throw std::logic_error("overlap");
            word[z]=alphabet[basecol+j];
        }
    }
    basecol+=group;
}

// A single table for the last row suffices, even deep in recursion.
// A lookup always requires an exact match, including all high bits.
struct Table {
    Vec tab;
    int bits=1;
    std::size_t index(U m)const{return ((m^(m>>29))*0x9e3779b97f4a7c15ULL)>>(64-bits);}
    void build(const Vec& rows){
        bits=1;
        while((1ULL<<bits)<rows.size()*2+1) ++bits;
        tab.assign(1ULL<<bits,0);
        for(U m:rows){
            auto k=index(m);
            while(tab[k] && tab[k]!=m) k=(k+1)&(tab.size()-1);
            tab[k]=m;
        }
    }
    bool has(U m)const{
        ++lookups;
        auto k=index(m);
        while(tab[k] && tab[k]!=m) k=(k+1)&(tab.size()-1);
        return tab[k]!=0;
    }
} last;
struct Level {Vec pool[2], incident;};
Level depth[16];
std::vector<std::pair<int,U>> solution;
void sift(Vec& dst,const Vec& src,std::size_t start,U m){
    comparisons+=src.size()-start;
    dst.resize(src.size()-start);
    std::size_t k=0;
    for(std::size_t j=start;j<src.size();++j) {
        U z=src[j];
        dst[k]=z;
        k+=!(m&z);
    }
    dst.resize(k);
}
// x long rows followed by y short ones. If all remaining sizes agree,
// one of the rows must cover a distinguished uncovered point.
bool cover(U rem,int x,int y){
    int d=x+y, t=x?0:1, end=y?1:0;
    if(d==1){
        if(!last.has(rem)) return false;
        solution.emplace_back(end,rem);
        return true;
    }
    auto &pool=depth[d].pool[t];
    if(pool.empty())return false;
    if(d==2){
        for(U p:pool)if((t!=end || (p&(rem&-rem))) && last.has(rem^p)){
            solution.emplace_back(t,p);
            solution.emplace_back(end,rem^p);
            return true;
        }
        return false;
    }
    if(d==3){
        ++steps;
        auto &other=depth[d].pool[x>1 ? 0:1];
        if(other.empty()) return false;
        U pivot=t==end ? rem&-rem:0;
        for(std::size_t i=0;i<pool.size();++i){
            U a=pool[i];
            if(pivot && !(a&pivot))continue;
            std::size_t start=x==2 ? i+1:0;
            comparisons+=other.size()-start;
            for(std::size_t j=start;j<other.size();++j){
                U b=other[j];
                if(!(a&b) && last.has(rem^a^b)){
                    solution.emplace_back(t,a);
                    solution.emplace_back(x>1?0:1,b);
                    solution.emplace_back(end,rem^a^b);
                    return true;
                }
            }
        }
        return false;
    }
    if(steps>=limit) return false;
    ++steps;
    auto &inc=depth[d].incident;
    if(t==end){
        U bit=rem&-rem;
        inc.clear();
        std::size_t k=0;
        for(U z:pool) {
            if(z&bit) inc.push_back(z);
            else pool[k++]=z;
        }
        pool.resize(k);
    }
    auto &choices=t==end ? inc:pool;
    for(std::size_t i=0;i<choices.size() && steps<limit;++i){
        U p=choices[i];
        if(x>1) sift(depth[d-1].pool[0],pool,t==end ? 0:i+1,p);
        if(y>1) sift(depth[d-1].pool[1],depth[d].pool[1],0,p);
        if(cover(rem^p,x-(x>0),y-(x==0))){
            solution.emplace_back(t,p);
            return true;
        }
    }
    return false;
}
bool attempt(int x,int y,int anchor){
    int i=-1,t=x ? 0:1;
    Mask full=(Mask(1)<<orbits)-1, used=0;
    if(anchor>=0 || orbits>64 || x+y>=6) {
        i=anchor>=0 ? anchor:int(rng()%libs[t].masks.size());
        used=libs[t].masks[i];
        if(t) --y;else --x;
    }
    Mask left=full^used;
    int sz=orbits-(i<0 ? 0:libs[t].k);
    if(sz>64 || sz<1) throw std::runtime_error("unsupported tail size");
    for(int a=0;a<2;++a) if(a ? y:x){
        auto &v=depth[x+y].pool[a];
        v.clear();
        for(Mask z:libs[a].masks) if(!(z&used)) v.push_back(compress(z,left));
        if(anchor>=0){
            std::sort(v.begin(),v.end());
            v.erase(std::unique(v.begin(),v.end()),v.end());
        }
        std::shuffle(v.begin(),v.end(),rng);
    }
    last.build(depth[x+y].pool[y?1:0]);
    if(!cover(~U(0)>>(64-sz),x,y))return false;
    if(i>=0)put(t,i);
    for(auto [a,p]:solution){
        const auto &l=libs[a];
        auto it=std::find_if(l.masks.begin(),l.masks.end(),
              [&](Mask z){return !(z&used) && compress(z,left)==p;});
        if(it==l.masks.end())throw std::logic_error("lift failure");
        put(a,int(it-l.masks.begin()));
    }
    return true;
}
}
int main(int argc,char**argv)try{
    const bool anchored=argc==13 && std::string(argv[12])=="--anchor";
    if(argc!=12 && !anchored) throw std::runtime_error(
        "quotient n period(0=reflection) rows long_size long_file short_file base_cap seed attempts steps core_or_dash [--anchor]");
    n=std::stoi(argv[1]);period=std::stoi(argv[2]);
    int rows=std::stoi(argv[3]), size=std::stoi(argv[4]),cap=std::stoi(argv[7]);
    U seed=std::stoull(argv[8]), attempts=std::stoull(argv[9]);
    limit=std::stoull(argv[10]);
    if(n<3 || n>256 || period<0 || period>n || rows<1 || rows>15 || size<2 || size>32 || cap<0)
        throw std::runtime_error("invalid parameters");
    rng.seed(seed);
    prepare(std::string(argv[11])=="-" ? std::string(n,'.'):argv[11]);
    int y=size*rows-orbits,x=rows-y;
    if(x<0 || y<0 || basecol+rows*group>36)throw std::runtime_error("bad size profile");
    if(anchored && (!period || rows<2 || orbits-(x ? size:size-1)>64))
        throw std::runtime_error("anchoring needs a translation and a tail of 1..64 sites");
    if(x) read(libs[0],argv[5],size,cap);
    if(y) read(libs[1],argv[6],size-1,cap);
    // Affine maps permute translation cosets. The first row of its size
    // can be returned to a base by applying its inverse map to all rows.
    std::vector<int> anchors;
    if(anchored){
        const auto& lifts=libs[x ? 0:1].lifts;
        for(std::size_t i=0;i<lifts.size();++i)
            if(lifts[i].scale==1 && lifts[i].offset==0) anchors.push_back(int(i));
        attempts=std::min<U>(attempts,anchors.size());
    }
    double prep=double(std::clock())/CLOCKS_PER_SEC;
    U done=0;
    bool found=false;
    if((!x || !libs[0].masks.empty()) && (!y || !libs[1].masks.empty())){
        while(done<attempts && steps<limit) {
            ++done;
            found=attempt(x,y,anchored ? anchors[done-1]:-1);
            if(found || (!anchored && orbits<=64 && rows<6))break;
        }
    }
    std::cerr<<"{";
    if(anchored) std::cerr<<"\"anchored\":true,";
    std::cerr<<"\"n\":"<<n<<",\"period\":"<<period<<",\"q\":"<<orbits
             <<",\"size\":"<<size<<",\"profile\":["<<x<<","<<y<<"],\"seed\":"<<seed
             <<",\"eligible\":["<<libs[0].masks.size()<<","<<libs[1].masks.size()
             <<"],\"attempts\":"<<done<<",\"nodes\":"<<steps<<",\"comparisons\":"<<comparisons
             <<",\"lookups\":"<<lookups<<",\"found\":"<<(found?"true":"false")
             <<",\"prep_cpu_s\":"<<prep<<",\"cpu_s\":"<<double(std::clock())/CLOCKS_PER_SEC<<"}\n";
    if(found)std::cout<<"cyclic\t"<<n<<'\t'<<basecol<<"\t0\t"<<word<<'\n';
    return 0;
} catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}
