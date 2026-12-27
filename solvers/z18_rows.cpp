// Exact replacement of k arbitrary rows. A new row must avoid each
// column quadruple already covered by three of the fixed rows.
#include <bit>
#include <array>
#include <vector>
#include <fstream>
#include <set>
#include <algorithm>
#include <iostream>
#include <ctime>
#include <string>
using namespace std;
using Mask=unsigned;
Mask row[18],base[18];
long long subsets,states,candidates;
bool complete(int n,int need,Mask ceiling) {
    ++states;
    if(n==18) return need<=0;
    int minimum=max(0,(need+17-n)/(18-n));
    if(minimum>popcount(ceiling)) return false;
    // ban[a][b][c] contains columns that would complete a forbidden
    // quadruple with a<b<c. Increasing order suffices.
    Mask ban[18][18][18]{};
    for(int i=0;i<n;++i) for(int j=0;j<i;++j) for(int k=0;k<j;++k) {
        Mask common=row[i]&row[j]&row[k];
        for(Mask a=common;a;a&=a-1)
        for(Mask b=a&(a-1);b;b&=b-1)
        for(Mask c=b&(b-1);c;c&=c-1)
            ban[countr_zero(a)][countr_zero(b)][countr_zero(c)] |= c&(c-1);
    }
    auto visit=[&](auto&& self,Mask old,Mask pool)->bool {
        int size=popcount(old);
        if(size>=minimum && (size<popcount(ceiling) || old<=ceiling)) {
            ++candidates;
            row[n]=old;
            if(complete(n+1,need-size,old)) return true;
        }
        if(size>=popcount(ceiling)) return false;
        while(pool && size+popcount(pool)>=minimum) {
            int c=countr_zero(pool);
            pool&=pool-1;
            Mask next=pool;
            for(Mask a=old;a;a&=a-1)
            for(Mask b=a&(a-1);b;b&=b-1)
                next &= ~ban[countr_zero(a)][countr_zero(b)][c];
            if(self(self,old|(1u<<c),next)) return true;
        }
        return false;
    };
    return visit(visit,0,(1u<<18)-1);
}
int main(int argc,char** argv) {
    if(argc!=3 && argc!=4) return 2;
    int k=stoi(argv[1]),tr=stoi(argv[2]);
    if(k<1 || k>18 || tr<0 || tr>1) return 2;
    for(int r=0;r<18;++r) for(int c=0;c<18;++c) {
        char ch;
        if(!(cin>>ch) || (ch!='1' && ch!='0')) return 2;
        if(ch=='1') base[tr?c:r]|=1u<<(tr?r:c);
    }
    vector<array<int,18>> group;
    if(argc==4) {
        ifstream f(argv[3]);
        int swapSides;
        while(f>>swapSides) {
            array<int,18> a,b;
            for(auto& p:a) if(!(f>>p) || p<0 || p>=18) return 2;
            for(auto& p:b) if(!(f>>p) || p<0 || p>=18) return 2;
            if(swapSides) continue;
            if(tr) swap(a,b);
            if(set<int>(a.begin(),a.end()).size()!=18) return 2;
            // Verify that permuting rows preserves the column multiset.
            multiset<Mask> before,after;
            for(int j=0;j<18;++j) {
                Mask x=0,y=0;
                for(int i=0;i<18;++i) if(base[i]>>j&1) {
                    x|=1u<<i;
                    y|=1u<<a[i];
                }
                before.insert(x);
                after.insert(y);
            }
            if(before!=after) return 2;
            group.push_back(a);
        }
        if(group.empty()) return 2;
    }
    // Near misses may already contain rectangles. Each must meet
    // the replaced row set, or it survives unchanged.
    vector<Mask> conflicts;
    for(int i=0;i<18;++i) for(int j=0;j<i;++j)
    for(int h=0;h<j;++h) for(int l=0;l<h;++l)
        if(popcount(base[i]&base[j]&base[h]&base[l])>=4)
            conflicts.push_back((1u<<i)|(1u<<j)|(1u<<h)|(1u<<l));
    for(Mask s=0;s<(1u<<18);++s) if(popcount(s)==k) {
        bool skip=false;
        for(const auto& a:group) {
            Mask t=0;
            for(int i=0;i<18;++i) if(s>>i&1) t|=1u<<a[i];
            if(t>s) skip=true; // largest representative, unlike verifier
        }
        for(Mask edge:conflicts) if(!(s&edge)) skip=true;
        if(skip) continue;
        ++subsets;
        int n=0,need=197;
        for(int i=0;i<18;++i) if(!(s>>i&1)) {
            row[n++]=base[i];
            need-=popcount(base[i]);
        }
        if(complete(n,need,(1u<<18)-1)) {
            for(Mask r:row) {
                for(int j=0;j<18;++j) cout<<((r>>j)&1);
                cout<<'\n';
            }
            return 0;
        }
    }
    cerr<<"excluded k="<<k<<" transpose="<<tr<<" subsets="<<subsets
        <<" states="<<states<<" candidates="<<candidates<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
}
