// Sorted deletion prefixes. Count individually available insertions only.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <algorithm>
using namespace std;
using Mask = uint64_t;
struct Hole {
    Mask full=0, hit[196]{}, suffix[197]{};
    array<int,15> edge[64];
    struct Entry { Mask m; int budget, value; };
    static constexpr unsigned slots=32768;
    Entry cache[slots];

    // Maximum suffix start allowing a cover with at most t positions.
    // Cache collisions only evict entries. Try positions in descending
    // order so an earlier dominating choice also has a better index.
    int limit(Mask m,int t) {
        if(!m) return 196;
        if(!t) return -1;
        Entry& entry=cache[(m*11400714819323198485ULL)>>49];
        if(entry.m==m && entry.budget==t) return entry.value;
        int best=-1;
        const auto& row=edge[countr_zero(m)];
        Mask options[15];
        int n=0;
        for(int i=14;i>=0;--i) {
            int p=row[i];
            if(p<=best) break;
            Mask rest=m & ~hit[p];
            if(!rest) { best=p; break; }
            if(t==1) continue;
            bool redundant=false;
            for(int j=0;j<n;++j)
                if(!(options[j] & ~rest)) { redundant=true; break; }
            if(redundant) continue;
            options[n++]=rest;
            best=max(best,min(p,limit(rest,t-1)));
        }
        entry={m,t,best};
        return best;
    }
} holes[128];
struct Live { int h; Mask m; };
uint64_t counts[129], nodes[10];
int threshold;
void visit(int start,int left,const Live* live,int n) {
    ++nodes[left];
    if (!left) { ++counts[n]; return; }
    Live next[128];
    for (int p=start;p<=196-left;++p) {
        int k=0;
        for (int i=0;i<n;++i) {
            if (k+n-i<threshold) break;
            auto [h,m]=live[i];
            Hole& z=holes[h];
            m &= ~z.hit[p];
            if ((m & ~z.suffix[p+1])) continue;
            if (left==1 ? m!=0 : z.limit(m,left-1)<=p) continue;
            next[k++]={h,m};
        }
        if (k>=threshold) visit(p+1,left-1,next,k);
    }
}
int main(int argc,char** argv) {
    if (argc!=3) throw runtime_error("depth threshold < benchmark");
    int d=stoi(argv[1]);
    threshold=stoi(argv[2]);
    if (d<0 || d>9 || threshold<1 || threshold>128) return 2;
    int id[18][18],a=0,b=0;
    for(auto& row:id) for(int& x:row) {
        char ch;
        if(!(cin>>ch) || (ch!='1' && ch!='0')) return 2;
        x=ch=='1'?a++:~b++;
    }
    if(a!=196 || b!=128) return 2;
    int edges=0;
    for(unsigned s=0;s<(1u<<18);++s) if(popcount(s)==4) {
        int common=0, missing[18]{};
        for(int i=0;i<18;++i) {
            for(int j=0;j<18;++j) if((s>>j&1) && id[i][j]<0) ++missing[i];
            common+=!missing[i];
        }
        if(common>3) return 2;
        if(common!=3) continue;
        for(int i=0;i<18;++i) if(missing[i]==1) {
            int j=0;
            while(!(s>>j&1) || id[i][j]>=0) ++j;
            Hole& z=holes[~id[i][j]];
            int e=popcount(z.full),t=0;
            if(e==64) return 2;
            Mask bit=Mask(1)<<e;
            z.full|=bit;
            ++edges;
            for(int r=0;r<18;++r) if(!missing[r] || r==i)
                for(int c=0;c<18;++c) if((s>>c&1) && id[r][c]>=0) {
                    int p=id[r][c];
                    z.hit[p]|=bit;
                    z.edge[e][t++]=p;
                }
            if(t!=15) return 2;
        }
    }
    Live root[128];
    int n=0,mincost=65;
    for(int h=0;h<128;++h) {
        auto& z=holes[h];
        for(int p=195;p>=0;--p) z.suffix[p]=z.suffix[p+1]|z.hit[p];
        int c=0; while(c<=d && z.limit(z.full,c)<0) ++c;
        mincost=min(mincost,c);
        if(c<=d) root[n++]={h,z.full};
    }
    cout<<"edges "<<edges<<" min (capped at d+1) "<<mincost<<" eligible "<<n<<endl;
    if(n>=threshold) visit(0,d,root,n);
    for(int i=threshold;i<=128;++i) if(counts[i]) cout<<i<<" -> "<<counts[i]<<'\n';
    cout<<"nodes by remaining budget";
    for(int i=0;i<=d;++i) cout<<" "<<nodes[i];
    cout<<endl;
}
