// Independent labelled trade census. Compute the set of possible LARGEST
// elements of covers by union over a pivot, then threshold these sets.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Set=array<Mask,4>;
struct Hole {
    int cell;
    Mask all=0, hits[196]{};
    vector<vector<int>> edges;
    struct Entry { Mask key; int t; Set ans; };
    Entry cache[16384]{};
    Set maxima(Mask m,int t) {
        if(!m) return {~0ULL,~0ULL,~0ULL,~0ULL}; // handled separately at pivot
        if(!t) return {};
        auto& e=cache[(m*0x9e3779b97f4a7c15ULL)>>50];
        if(e.key==m && e.t==t) return e.ans;
        Set a{};
        for(int p:edges[countr_zero(m)]) {
            Mask rest=m&~hits[p];
            if(!rest) {
                a[p/64]|=1ULL<<(p%64);
                if(t>1) {
                    a[p/64]|=~0ULL<<(p%64);
                    for(int j=p/64+1;j<4;j++) a[j]=~0ULL;
                }
            } else if(t>1) {
                Set b=maxima(rest,t-1);
                // Map q to max(q,p), collapsing lower bits into p.
                Mask low=b[p/64]&((1ULL<<(p%64))-1);
                for(int j=0;j<p/64;j++) low|=b[j];
                if(low) a[p/64]|=1ULL<<(p%64);
                a[p/64]|=b[p/64]&(~0ULL<<(p%64));
                for(int j=p/64+1;j<4;j++) a[j]|=b[j];
            }
        }
        e={m,t,a};
        return a;
    }
} holes[128];
struct State { int i; Mask m; Set next; };
unsigned col[18];
vector<int> ones,del;
int goal,lo,hi;
long long tries,valid,nodes;
void check(State* s,int n,int k) {
    if(!k) {
        tries++;
        for(int a=0;a<18;a++) for(int b=0;b<a;b++)
        for(int c=0;c<b;c++) for(int d=0;d<c;d++)
            if(popcount(col[a]&col[b]&col[c]&col[d])>3) return;
        if(valid++) return;
        cerr<<"witness\n";
        for(auto v:col) cerr<<v<<" ";
        cerr<<endl;
        return;
    }
    while(n>=k) {
        int x=holes[s[--n].i].cell;
        col[x%18]^=1u<<(x/18);
        check(s,n,k-1);
        col[x%18]^=1u<<(x/18);
    }
}
void visit(State* s,int n,int t,int end) {
    nodes++;
    if(!t) {
        for(int x:del) cout<<x<<" ";
        cout<<"|";
        for(int i=0;i<n;i++) cout<<" "<<holes[s[i].i].cell;
        cout<<'\n';
        check(s,n,goal);
        return;
    }
    for(int w=(end-1)/64;w>=0;--w) {
        Mask count[8]{};
        for(int i=0;i<n;i++) {
            Mask carry=s[i].next[w];
            for(int j=0;carry;j++) {
                Mask b=count[j]&carry;
                count[j]^=carry;
                carry=b;
            }
        }
        Mask ok=~0ULL;
        for(int j=0;j<8;j++) ok=(goal>>j&1)?ok&count[j]:ok|count[j];
        for(;ok;ok&=ok-1) {
            int p=w*64+countr_zero(ok);
            if(p>=end || p<t-1 || (del.empty() && (p<lo || p>=hi))) continue;
            State a[128];
            int k=0;
            for(int i=0;i<n;i++) if(s[i].next[w]>>(p%64)&1) {
                auto& h=holes[s[i].i];
                Mask m=s[i].m&~h.hits[p];
                if(t==1) assert(!m);
                a[k++]={s[i].i,m,t==1?Set{}:h.maxima(m,t-1)};
            }
            assert(k>=goal);
            int x=ones[p];
            del.push_back(x);
            col[x%18]^=1u<<(x/18);
            visit(a,k,t-1,p);
            col[x%18]^=1u<<(x/18);
            del.pop_back();
        }
    }
}
int main(int argc,char** argv) {
    if(argc!=5) return 2;
    int depth=stoi(argv[1]);
    goal=stoi(argv[2]); lo=stoi(argv[3]); hi=stoi(argv[4]);
    assert(depth>=1 && depth<=8 && goal>=1 && goal<=128 && 0<=lo && lo<hi && hi<=196);
    int id[324],n=0;
    for(int x=0;x<324;x++) {
        char c;
        if(!(cin>>c)) return 2;
        if(c=='1') {
            ones.push_back(x);
            col[x%18]|=1u<<(x/18);
        } else {
            assert(c=='0' && n<128);
            id[x]=n; holes[n++].cell=x;
        }
    }
    assert(n==128);
    int total=0;
    for(unsigned r=0;r<1<<18;r++) if(popcount(r)==4)
    for(unsigned c=0;c<1<<18;c++) if(popcount(c)==4) {
        int missing=0,x=-1;
        for(unsigned j=c;j && missing<=1;j&=j-1) {
            unsigned b=r&~col[countr_zero(j)];
            if(b) { missing+=popcount(b); x=18*countr_zero(b)+countr_zero(j); }
        }
        assert(missing);
        if(missing!=1) continue;
        Hole& h=holes[id[x]];
        assert(h.edges.size()<64);
        Mask bit=1ULL<<h.edges.size();
        h.all|=bit;
        h.edges.emplace_back();
        for(int i=0;i<196;i++) if((r>>(ones[i]/18)&1) && (c>>(ones[i]%18)&1)) {
            h.edges.back().push_back(i); h.hits[i]|=bit;
        }
        assert(h.edges.back().size()==15);
        total++;
    }
    assert(total==3480);
    State s[128];
    for(int i=0;i<n;i++) s[i]={i,holes[i].all,holes[i].maxima(holes[i].all,depth)};
    visit(s,n,depth,196);
    cerr<<lo<<" "<<hi<<" nodes "<<nodes<<" attempts "<<tries<<" valid "<<valid<<endl;
}
