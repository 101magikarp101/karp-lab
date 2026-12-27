// Build a three-colour reflection-invariant union without requiring
// an impossible reflection-invariant large Sidon class.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <vector>
#include <string>

namespace {
using Row=std::vector<int>;
using Key=std::array<std::uint8_t,12>;
struct Entry { Key key; int row, origin, scale; };
int n,r,s,missing;
int inv[257];
std::vector<Row> bases;
std::vector<Entry> entries;
std::uint64_t joined=0, tested=0, cores=0;
int mod(int z) {z%=n;return z<0 ? z+n:z;}
Row transform(const Row& a,int o,int u) {
    Row t;
    for (int x:a) t.push_back(mod((x-o)*u));
    std::sort(t.begin(),t.end());
    return t;
}
void index_row(int i){
    auto &row=bases[i];
    for(unsigned m=0;m<(1U<<r);++m) if(std::popcount(m)==s){
        int z[12]{}, t=0;
        for(int a=0;a<r;++a) if(m>>a&1) z[t++]=row[a];
        Entry e{{},i,0,0};
        for(int a=0;a<s;++a) for(int b=0;b<s;++b){
            int u=inv[mod(z[b]-z[a])];
            if(!u) continue;
            Key k{};
            for(int c=0;c<s;++c) k[c]=mod((z[c]-z[a])*u);
            for(int c=1;c<s;++c) for(int j=c;j>0 && k[j]<k[j-1];--j) std::swap(k[j],k[j-1]);
            if(!e.scale || k<e.key) e={k,i,z[a],u};
        }
        if(e.scale) entries.push_back(e);
    }
}
bool sidon(const Row &a){
    bool seen[257]={};
    for(int x:a) for(int y:a) if(x!=y){
        int d=x-y; if(d<0) d+=n;
        if(seen[d]) return false;
        seen[d]=true;
    }
    return true;
}
void join(const Entry& ea,const Entry& eb){
    Row a=transform(bases[ea.row],ea.origin,ea.scale);
    Row b=transform(bases[eb.row],eb.origin,eb.scale);
    Row x,y;
    std::set_difference(a.begin(),a.end(),b.begin(),b.end(),std::back_inserter(x));
    if(int(x.size())!=r-s) return;
    std::set_difference(b.begin(),b.end(),a.begin(),a.end(),std::back_inserter(y));
    ++joined;
    // f(v)=H-v in the aligned coordinates. The two colours are
    // a and f(b). Any pairs internal to x or y shorten the third
    // colour by two sites. A fixed point here has the same effect,
    // since then the third colour no longer needs the centre.
    unsigned char count[257]{};
    for(const auto* row:{&x,&y})
        for(std::size_t i=0;i<row->size();++i)
            for(std::size_t j=i+(n%2==0);j<row->size();++j)
                ++count[((*row)[i]+(*row)[j])%n];
    bool forbidden[257]{};
    for(int v:a) for(int w:b) forbidden[(v+w)%n]=true;
    bool xa[257]{},yb[257]{};
    for(int v:x) xa[v]=true;
    for(int v:y) yb[v]=true;
    int h=1-n%2;
    Row c;
    c.reserve(2*r+1);
    for(int H=0;H<n;++H) {
        if(count[H]!=missing || forbidden[H] || (n%2==0 && H%2==0)) continue;
        ++tested;
        c.clear();
        int center=(H+(H%2)*n)/2;
        if(n%2 && !xa[center] && !yb[center]) c.push_back(center);
        for(int v:x) if(!xa[mod(H-v)]) c.push_back(mod(H-v));
        for(int v:y) if(!yb[mod(H-v)]) c.push_back(v);
        if(!sidon(c)) continue;
        int t=mod(h-H);
        if(t%2) t+=n;
        t/=2;
        ++cores;
        std::string w(n,'.');
        for(int v:a) w[mod(v+t)]='0';
        for(int v:b) w[mod(H-v+t)]='1';
        for(int v:c) w[mod(t+v)]='2';
        std::cout<<w<<'\n';
    }
}
}
int main(int argc,char**argv) try {
    if(argc!=4 && argc!=5) throw std::runtime_error("core n r common [internal] < bases");
    missing=argc==5 ? std::stoi(argv[4]) : 0;
    n=std::stoi(argv[1]);r=std::stoi(argv[2]);s=std::stoi(argv[3]);
    if(n<3 || n>256 || r<4 || r>12 || s<2 || s>=r || missing<0 || missing>2 || r-s<=missing) throw std::runtime_error("bad input");
    for(int a=1;a<n;++a)for(int b=1;b<n;++b) if(a*b%n==1)inv[a]=b;
    std::string line;
    while(std::getline(std::cin,line)){
        std::istringstream is(line);
        Row row;
        for(int x;is>>x;) {
            if(x<0 || x>=n || (!row.empty() && x<=row.back())) throw std::runtime_error("base");
            row.push_back(x);
        }
        if(int(row.size())!=r || !sidon(row)) throw std::runtime_error("base not a Sidon set");
        bases.push_back(row);
    }
    for(int i=0;i<int(bases.size());++i)index_row(i);
    std::sort(entries.begin(),entries.end(),[](const Entry&a,const Entry&b){
        return a.key<b.key;
    });
    for(std::size_t i=0;i<entries.size();++i)
        for(std::size_t j=i+1;j<entries.size() && entries[j].key==entries[i].key;++j)
            join(entries[i],entries[j]);
    std::cerr<<"{\"n\":"<<n<<",\"r\":"<<r<<",\"s\":"<<s<<",\"internal\":"<<missing<<",\"entries\":"<<entries.size()
             <<",\"joined\":"<<joined<<",\"tested\":"<<tested<<",\"cores\":"<<cores
             <<",\"cpu_s\":"<<double(std::clock())/CLOCKS_PER_SEC<<"}\n";
} catch(const std::exception &e){std::cerr<<e.what()<<"\n";return 1;}
