// Generate a library of cyclic rulers modulo Aff(1,Z/m).
// Useful for construction. The upper-bound replay is a separate program.
#include <algorithm>
#include <bitset>
#include <ctime>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
constexpr int MAX=256;
using Bits=std::bitset<MAX>;
using Row=std::vector<int>;
int n,len,limit;
Bits all,ban[MAX][MAX];
Row units,cur;
std::set<Row> orbits;
std::uint64_t visits=0,hits=0;

Bits shift(const Bits &bits,int a) {
    return ((bits << a) | (bits >> (n-a))) & all;
}
void triple(int x,int y,int z) {
    if(x==y || x==z || y==z) return;
    ban[x][y].set(z);ban[y][x].set(z);
    ban[x][z].set(y);ban[z][x].set(y);
    ban[y][z].set(x);ban[z][y].set(x);
}
void record() {
    ++hits;
    // Give each orbit a unique representative, comparing only
    // affine images with 0 and 1 present.
    Row other;
    other.reserve(len);
    for(int i=0;i<len;++i) for(int j=0;j<len;++j) {
        int d=(cur[j]-cur[i]+n)%n;
        static int inv[MAX];
        if(!inv[d]) {
            inv[d]=-1;
            for(int u:units) if((u*d)%n==1) {inv[d]=u;break;}
        }
        if(inv[d]<0) continue;
        other.clear();
        for(int x:cur) other.push_back(((x-cur[i]+n)*inv[d])%n);
        std::sort(other.begin(),other.end());
        if(other<cur) return;
    }
    if(orbits.insert(cur).second){
        for(int x:cur) std::cout<<x<<' ';
        std::cout<<'\n';
    }
}
// alive holds the candidates greater than the last mark that
// would be legal individually. Masks s,d hold DISTINCT-pair sums
// and directed nonzero differences, respectively.
bool extend(Bits alive,Bits s,Bits d){
    ++visits;
    int left=len-int(cur.size());
    if(left==0){
        record();
        return limit>0 && int(orbits.size())>=limit;
    }
    if(int(alive.count())<left) return false;
    while(alive.any()){
        int x=int(alive._Find_first());
        alive.reset(x);
        if(left==1){
            cur.push_back(x);
            record();
            cur.pop_back();
            if(limit>0 && int(orbits.size())>=limit) return true;
            continue;
        }
        Bits kill=shift(s,n-x)|shift(d,x);
        if(n%2==0) kill.set((x+n/2)%n);
        for(int y:cur) kill|=ban[x][y];
        Bits next=alive&~kill;
        if(int(next.count())>=left-1){
            Bits sums=s,diffs=d;
            for(int y:cur){
                sums.set((x+y)%n);
                diffs.set(x-y);
                diffs.set(n-x+y);
            }
            cur.push_back(x);
            if(extend(next,sums,diffs)) return true;
            cur.pop_back();
        }
        if(int(alive.count())<left) break;
    }
    return false;
}
}
int main(int argc,char**argv) try {
    if(argc!=4) throw std::runtime_error("usage: modular n marks max_orbits (0 for all)");
    n=std::stoi(argv[1]);len=std::stoi(argv[2]);limit=std::stoi(argv[3]);
    if(n<5 || n>MAX || len<3 || len>n || limit<0) throw std::runtime_error("bad parameters");
    for(int a=0;a<n;++a){
        all.set(a);
        if(std::gcd(a,n)==1) units.push_back(a);
        for(int d=1;d<n;++d) triple(a,(a+d)%n,(a+2*d)%n);
    }
    bool stopped=false;
    for(int t=3;t<n;++t){
        if(!ban[0][1].test(t) && (n%2 || (t!=n/2 && t!=1+n/2))){
            cur={0,1,t};
            Bits options=all&~(ban[0][1]|ban[0][t]|ban[1][t]);
            for(int x=0;x<=t;++x) options.reset(x);
            if(t+1<n) options.reset(t+1);
            options.reset((1+n-t)%n);
            if(n%2==0) for(int x:cur) options.reset((x+n/2)%n);
            Bits sums,diffs;
            for(int x:cur) for(int y:cur) if(x!=y){
                sums.set((x+y)%n);diffs.set((n+x-y)%n);
            }
            if(extend(options,sums,diffs)){stopped=true;break;}
        }
        // From now on no ordered triple in an admissible row may
        // be equivalent to (0,1,t) under a unit multiplier.
        for(int a=0;a<n;++a) for(int u:units) triple(a,(a+u)%n,(a+t*u)%n);
    }
    std::cerr<<"{\"n\":"<<n<<",\"marks\":"<<len<<",\"orbits\":"<<orbits.size()
             <<",\"visits\":"<<visits<<",\"raw\":"<<hits<<",\"all_have_unit_by_count\":"
             <<(len*(len-1)>n-1-int(units.size())?"true":"false")
             <<",\"stopped_early\":"<<(stopped?"true":"false")
             <<",\"cpu_s\":"<<double(std::clock())/CLOCKS_PER_SEC<<"}\n";
} catch(const std::exception &e){std::cerr<<e.what()<<"\n";return 1;}
