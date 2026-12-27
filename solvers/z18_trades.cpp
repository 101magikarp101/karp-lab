// Search insertion cliques. At each extension solve a transversal problem
// for all rectangles in the augmented matrix, including multi-hole ones.
#include <algorithm>
#include <array>
#include <cstdint>
#include <bit>
#include <bitset>
#include <ctime>
#include <fstream>
#include <set>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using Cells=bitset<324>;
using Vertices=bitset<128>;
int original[18],grid[18],hole[128],budget,target;
Vertices adj[128];
vector<Cells> constraints;
Cells removed;
long long calls, tried[16], feasible[16];

bool cover(int left) {
    ++calls;
    Cells pivot;
    size_t width=17;
    Cells packed;
    int bound=0;
    for(const auto& e:constraints) if((e&removed).none()) {
        if((packed&e).none()) {
            if(++bound>left) return false;
            packed|=e;
        }
        if(e.count()<width) { pivot=e; width=e.count(); }
    }
    if(width==17) return true;
    // A deletion hitting a subset of another's uncovered rectangles
    // can be replaced by that other deletion without increasing cost.
    vector<int> options;
    for(int p=pivot._Find_first();p<324;p=pivot._Find_next(p)) {
        Cells dominate=pivot;
        for(const auto& e:constraints)
            if(e[p] && (e&removed).none()) dominate &= e;
        if(int(dominate._Find_first())==p) {
            // Retain p unless a higher numbered dominator is strictly better.
            bool keep=true;
            for(int q=dominate._Find_next(p);q<324;q=dominate._Find_next(q))
                for(const auto& e:constraints)
                    if(e[q] && !e[p] && (e&removed).none()) { keep=false; break; }
            if(keep) options.push_back(p);
        }
    }
    for(int p:options) {
        removed.set(p);
        if(cover(left-1)) return true;
        removed.reset(p);
    }
    return false;
}

// Only new rectangles through x need to be appended.
void append(int x) {
    int r=x/18,c=x%18;
    grid[r]|=1<<c;
    int rows=0;
    for(int i=0;i<18;++i) if(i!=r && (grid[i]>>c&1)) rows|=1<<i;
    for(int a=rows;a;a&=a-1)
    for(int b=a&(a-1);b;b&=b-1)
    for(int d=b&(b-1);d;d&=d-1) {
        int rs[]={r,countr_zero(unsigned(a)),countr_zero(unsigned(b)),countr_zero(unsigned(d))};
        int cols=grid[r]&~(1<<c);
        for(int i:rs) cols&=grid[i];
        for(int u=cols;u;u&=u-1)
        for(int v=u&(u-1);v;v&=v-1)
        for(int w=v&(v-1);w;w&=w-1) {
            Cells e;
            int js=(1<<c)|(u&-u)|(v&-v)|(w&-w);
            for(int i:rs) for(int k=js&original[i];k;k&=k-1)
                e.set(18*i+countr_zero(unsigned(k)));
            constraints.push_back(e);
        }
    }
}
void pop(int x,size_t size) {
    grid[x/18]&=~(1<<(x%18));
    constraints.resize(size);
}
// Pack up to 128 demands, starting from the most recent insertion.
using Bits=__uint128_t;
Bits hits[324];
int choices[128][15],widths[128];
int first(Bits m) {
    if(uint64_t(m)) return countr_zero(uint64_t(m));
    return 64+countr_zero(uint64_t(m>>64));
}
bool packedCover(Bits m,int left) {
    ++calls;
    if(!m) return true;
    if(!left) return false;
    int pivot=first(m);
    int ids[15],n=0;
    Bits rests[15];
    for(int i=0;i<widths[pivot];++i) {
        int p=choices[pivot][i];
        Bits rest=m & ~hits[p];
        if(!rest) { removed.set(p); return true; }
        if(left==1) continue;
        bool skip=false;
        for(int j=0;j<n;) {
            if(!(rests[j]&~rest)) { skip=true; break; }
            if(!(rest&~rests[j])) {
                --n;
                rests[j]=rests[n];
                ids[j]=ids[n];
            } else ++j;
        }
        if(!skip) { ids[n]=p; rests[n++]=rest; }
    }
    for(int i=0;i<n;++i) if(packedCover(rests[i],left-1)) {
        removed.set(ids[i]);
        return true;
    }
    return false;
}
bool solve() {

    fill_n(hits,324,Bits(0));
    Bits m=0;
    int i=0;
    for(auto it=constraints.rbegin();it!=constraints.rend() && i<128;++it) {
        Bits bit=Bits(1)<<i;
        m|=bit;
        widths[i]=0;
        for(int p=it->_Find_first();p<324;p=it->_Find_next(p)) {
            hits[p]|=bit;
            choices[i][widths[i]++]=p;
        }
        ++i;
    }
    // Infeasibility for a subset suffices. Otherwise check all demands.
    if(!packedCover(m,budget)) return false;
    if(constraints.size()<=128) return true;
    removed.reset();
    return cover(budget);
}
bool test(int depth) {
    removed.reset();
    ++tried[depth];
    if(!solve()) return false;
    ++feasible[depth];
    return true;
}
bool extend(int depth,Vertices pool) {
    while(depth+int(pool.count())>=target) {
        int i=pool._Find_first();
        if(!depth && i%8==0) cerr<<"root "<<i<<" calls "<<calls<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
        pool.reset(i);
        Vertices next=pool&adj[i];
        if(depth+1+int(next.count())<target) continue;
        size_t size=constraints.size();
        append(hole[i]);
        if(test(depth+1) && (depth+1==target || extend(depth+1,next))) return true;
        pop(hole[i],size);
    }
    return false;
}
// Choose one orbit at a time. Only use maps preserving the current
// pool, so the first insertion can be moved to a representative.
bool roots(const char* path) {
    ifstream f(path);
    vector<array<int,128>> maps;
    int tr;
    while(f>>tr) {
        int a[18],b[18];
        for(auto& p:a) if(!(f>>p) || p<0 || p>=18) throw runtime_error("row map");
        for(auto& p:b) if(!(f>>p) || p<0 || p>=18) throw runtime_error("col map");
        if(set<int>(a,a+18).size()!=18 || set<int>(b,b+18).size()!=18)
            throw runtime_error("not a permutation");
        array<int,128> perm;
        for(int i=0;i<128;++i) {
            int r=a[hole[i]/18],c=b[hole[i]%18];
            if(tr) swap(r,c);
            perm[i]=find(hole,hole+128,18*r+c)-hole;
            if(perm[i]==128) throw runtime_error("not a symmetry");
        }
        maps.push_back(perm);
    }
    if(maps.empty()) throw runtime_error("no input maps");
    Vertices pool;
    pool.set();
    while(int(pool.count())>=target) {
        int i=pool._Find_first();
        for(int j=pool._Find_next(i);j<128;j=pool._Find_next(j))
            if((pool&adj[j]).count()<(pool&adj[i]).count()) i=j;
        Vertices orbit;
        orbit.set(i);
        for(const auto& perm:maps) {
            bool keeps=true;
            for(int j=0;j<128;++j) if(pool[j]!=pool[perm[j]]) keeps=false;
            if(keeps) orbit.set(perm[i]);
        }
        cerr<<"pool "<<pool.count()<<" representative "<<i<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
        append(hole[i]);
        if(extend(1,pool&adj[i])) return true;
        pop(hole[i],0);
        pool &= ~orbit;
    }
    return false;
}
int main(int argc,char** argv) {
    if(argc!=3 && argc!=4) return 2;
    budget=stoi(argv[1]); target=stoi(argv[2]);
    if(budget<0 || budget>14 || target<2 || target>15) return 2;
    int n=0;
    for(int i=0;i<18;++i) for(int j=0;j<18;++j) {
        char ch;
        if(!(cin>>ch)) return 2;
        if(ch=='1') original[i]|=1<<j;
        else if(ch=='0' && n<128) hole[n++]=18*i+j;
        else return 2;
    }
    if(n!=128) return 2;
    copy_n(original,18,grid);
    for(int i=0;i<18;++i) for(int j=0;j<i;++j)
    for(int k=0;k<j;++k) for(int l=0;l<k;++l)
        if(popcount(unsigned(grid[i]&grid[j]&grid[k]&grid[l]))>=4) return 2;
    for(int i=0;i<128;++i) {
        append(hole[i]);
        for(int j=i+1;j<128;++j) {
            auto size=constraints.size();
            append(hole[j]);
            if(test(2)) { adj[i].set(j); adj[j].set(i); }
            pop(hole[j],size);
        }
        pop(hole[i],0);
        if(i%16==15) cerr<<i+1<<" rows "<<calls<<" calls "<<double(clock())/CLOCKS_PER_SEC<<" s\n";
    }
    cerr<<"edges "<<feasible[2]<<endl;
    bool ok=argc==4 ? roots(argv[3]) : extend(0,Vertices().set());
    for(int i=1;i<=target;++i) cerr<<i<<" feasible "<<feasible[i]<<" tested "<<tried[i]<<'\n';
    cerr<<"cover calls "<<calls<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<" found "<<ok<<endl;
    if(ok) for(int i=0;i<18;++i) {
        for(int j=0;j<18;++j) cout<<((grid[i]>>j&1) && !removed[18*i+j]);
        cout<<'\n';
    }
}
