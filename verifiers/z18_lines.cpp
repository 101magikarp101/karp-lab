// Independent whole-mask scan for line replacement. Input is the benchmark.
// A verified side exchange reduces columns to rows.
#include <algorithm>
#include <bit>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
#include <ctime>
using namespace std;
using U=unsigned;
constexpr U endmask=1u<<18;
vector<U> bysize[19],available[19],common;
bool loaded[19];
U orig[18],line[18];
long long nodes,sets;
int fixedCount;

void loadSize(int w) {
    if(loaded[w]) return;
    loaded[w]=true;
    available[w].clear();
    for(U x:bysize[w]) {
        bool ok=true;
        for(U y:common) if(popcount(x&y)>3) {ok=false; break;}
        if(ok) available[w].push_back(x);
    }
}
bool fillLines(int used,int deficit,int high,U floorMask) {
    ++nodes;
    if(used==18) return deficit<=0;
    for(int w=high;w>=0 && w*(18-used)>=deficit;--w) {
        loadSize(w);
        for(U x:available[w]) {
            if(w==high && x<floorMask) continue;
            // All old triples were checked while loading this weight.
            // Check every triple involving a previously appended row.
            bool ok=true;
            for(int i=fixedCount;i<used && ok;++i)
            for(int j=1;j<i && ok;++j) for(int k=0;k<j;++k)
                if(popcount(x&line[i]&line[j]&line[k])>3) {ok=false; break;}
            if(ok) {
                line[used]=x;
                if(fillLines(used+1,deficit-w,w,x)) return true;
            }
        }
    }
    return false;
}
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    // Explicit orientation modes need no symmetry on a near miss.
    bool plain=string(argv[2])=="rows" || string(argv[2])=="columns";
    bool transpose=string(argv[2])=="columns";
    int d=stoi(argv[1]);
    if(d<1 || d>18) return 2;
    for(int i=0;i<18;++i) for(int j=0;j<18;++j) {
        char c;
        if(!(cin>>c) || (c!='0' && c!='1')) return 2;
        if(c=='1') orig[transpose?j:i]|=1u<<(transpose?i:j);
    }
    // Require a duality, and validate all row reductions independently.
    ifstream maps(argv[2]);
    vector<vector<int>> permutations;
    bool dual=false;
    int tr;
    while(!plain && (maps>>tr)) {
        vector<int> a(18),b(18);
        for(auto* v:{&a,&b}) {
            U seen=0;
            for(int& i:*v) {
                if(!(maps>>i) || i<0 || i>=18 || (seen>>i&1)) return 2;
                seen|=1u<<i;
            }
        }
        for(int i=0;i<18;++i) for(int j=0;j<18;++j) {
            int r=a[i],c=b[j];
            if(tr) swap(r,c);
            if(((orig[i]>>j)^(orig[r]>>c))&1) return 2;
        }
        if(tr) dual=true;
        else permutations.push_back(a);
    }
    if(!plain && !dual) return 2;
    for(U x=0;x<endmask;++x) bysize[popcount(x)].push_back(x);
    for(U s=0;s<endmask;++s) if(popcount(s)==d) {
        bool skip=false;
        for(auto& a:permutations) {
            U t=0;
            for(int i=0;i<18;++i) if(s>>i&1) t|=1u<<a[i];
            if(t<s) skip=true;
        }
        if(skip) continue;
        ++sets;
        int deficit=197;
        fixedCount=0;
        for(int i=0;i<18;++i) if(!(s>>i&1)) {
            line[fixedCount++]=orig[i];
            deficit-=popcount(orig[i]);
        }
        fill_n(loaded,19,false);
        common.clear();
        for(int i=0;i<fixedCount;++i) for(int j=0;j<i;++j)
        for(int k=0;k<j;++k) {
            U y=line[i]&line[j]&line[k];
            if(popcount(y)>3) {
                common.push_back(y);
                for(int l=0;l<k;++l) if(popcount(y&line[l])>=4) skip=true;
            }
        }
        if(skip) continue;
        sort(common.begin(),common.end(),[](U x,U y){return popcount(x)>popcount(y);});
        if(fillLines(fixedCount,deficit,18,0)) {
            for(auto x:line) {
                for(int j=0;j<18;++j) cout<<((x>>j)&1);
                cout<<'\n';
            }
            return 0;
        }
    }
    cerr<<"excluded "<<d<<" lines, representatives "<<sets<<" nodes "<<nodes
        <<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
