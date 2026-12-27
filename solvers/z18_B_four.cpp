// Four regular orbits and two fixed points on both sides.
#include <algorithm>
#include <bit>
#include <bitset>
#include <iostream>
#include <vector>
#include <cstdlib>
using namespace std;
using U = unsigned;
using W = unsigned long long;
constexpr int N = 13;
struct State {
    W a[N][3] = {};
};
struct Row {
    U mask;
    State s;
};
bool join(const State &x, const State &y, State *out = nullptr) {
    for (int i=0; i<N; ++i) {
        auto a=x.a[i], b=y.a[i];
        if ((a[0]&b[2]) | (a[1]&b[1]) | (a[2]&b[0])) return false;
    }
    if (out) for (int i=0; i<N; ++i) {
        auto a=x.a[i], b=y.a[i];
        auto c=out->a[i];
        c[0]=a[0]|b[0];
        c[1]=a[1]|b[1]|(a[0]&b[0]);
        c[2]=a[2]|b[2]|(a[1]&b[0])|(a[0]&b[1]);
    }
    return true;
}
U perm[4][16], least[16];
U move4(U m,int g) {
    U r=m&3;
    for(int i=2;i<18;i+=4) r|=perm[g][(m>>i)&15]<<i;
    return r;
}
vector<U> fours;
vector<Row> rows[19], anchors[19];
U fixedrows[2], path[4];
long long nodes[5];
int limit_fixed;
int type(int j) {
    return ((fixedrows[0]>>j)&1)+2*((fixedrows[1]>>j)&1);
}
bool anchor(U m) {
    for(int j=2;j<18;j+=4) {
        U v=(m>>j)&15;
        if (least[v]!=v) return false;
        for(int h=2;h<j;h+=4)
            if(type(h)==type(j) && ((m>>h)&15)>v) return false;
    }
    return true;
}
void search(const State &state,int dep,int total,int high,int used) {
    ++nodes[dep];
    if (dep==4) {
        for (U m:fixedrows) cout<<bitset<18>(m)<<endl;
        for (U m:path) for(int g=0;g<4;g++) cout<<bitset<18>(move4(m,g))<<endl;
        exit(0);
    }
    for(int d=min(high,total); d*(4-dep)>=total; --d) {
        const auto &pool=dep?rows[d]:anchors[d];
        for(const Row &r:pool) {
            int add=popcount(r.mask&3);
            if(used+add>limit_fixed) continue;
            if(!dep && !anchor(r.mask)) continue;
            if(dep>=2 && d==high && path[dep-1]>r.mask) continue;
            State next;
            if(!join(state,r.s,&next)) continue;
            path[dep]=r.mask;
            search(next,dep+1,total-d,d,used+add);
        }
    }
}
void solve(bool klein, int target) {
    for(U m=0;m<16;m++) {
        least[m]=m;
        for(int g=0;g<4;g++) {
            U v=0;
            for(int i=0;i<4;i++) if((m>>i)&1) v|=1u<<(klein?(g^i):((g+i)%4));
            perm[g][m]=v;
            least[m]=min(least[m],v);
        }
    }
    fours.clear();
    for(auto &v:rows) v.clear();
    for(auto &v:anchors) v.clear();
    for(U m=0;m<1u<<18;m++) {
        bool canonical=true;
        for(int g=1;g<4;g++) if(move4(m,g)<m) canonical=false;
        if(canonical && popcount(m)==4) fours.push_back(m);
    }
    if(fours.size()>64*N) abort();
    for(U m=0;m<1u<<18;m++) {
        bool canonical=true, small=true;
        for(int g=1;g<4;g++) if(move4(m,g)<m) canonical=false;
        for(int i=2;i<18;i+=4) if(least[(m>>i)&15]!=((m>>i)&15)) small=false;
        if(!canonical && !small) continue;
        U orbit[4];
        for(int g=0;g<4;g++) orbit[g]=move4(m,g);
        if(popcount(orbit[0]&orbit[1]&orbit[2]&orbit[3])>=4) continue;
        Row r{m,{}};
        for(size_t i=0;i<fours.size();i++) {
            int c=0;
            for(U v:orbit) c+=((v&fours[i])==fours[i]);
            for(int j=0;j<c;j++) r.s.a[i/64][j]|=1ull<<(i%64);
        }
        if(canonical) rows[popcount(m)].push_back(r);
        if(small) anchors[popcount(m)].push_back(r);
    }
    // Fix the 2x2 corner. Any nonminimal number of full moving
    // orbits can be reduced by removing orbits of size four.
    for(int corner=15;corner>=0;--corner) for(int t=8;t>=0;--t) {
        int weight=popcount(U(corner));
        if (target%4==0 && corner!=0 && corner!=15) continue;
        if (target%4!=0 && weight>target%4) continue;
        if (weight==1 && corner!=1) continue;
        if (weight==2 && corner!=3 && corner!=5 && corner!=9) continue;
        if (weight==3 && corner!=7) continue;
        fill(nodes,nodes+5,0);
        limit_fixed=t;
        for(int a=0;a<=4;a++) for(int b=0;b<=4;b++) for(int c=0;c<=4;c++) {
            if(a+b+2*c!=t || a+b+c>4 || (!corner && a<b)) continue;
            fixedrows[0]=corner&3; fixedrows[1]=corner>>2;
            for(int j=0;j<a+b+c;j++) {
                if(j<a+c) fixedrows[0]|=15u<<(2+4*j);
                if(j>=a) fixedrows[1]|=15u<<(2+4*j);
            }
            State start;
            for(size_t i=0;i<fours.size();i++) {
                int h=0;
                for(U r:fixedrows) if((r&fours[i])==fours[i]) start.a[i/64][h++]|=1ull<<(i%64);
            }
            search(start,0,(target-weight+3)/4-t,18,0);
        }
        cerr<<klein<<" "<<corner<<" "<<t;
        for(auto v:nodes) cerr<<" "<<v;
        cerr<<endl;
    }
}
int main(int argc, char **argv) {
    int target=argc==2 ? atoi(argv[1]) : 196;
    if(target<192 || target>197) return 2;
    solve(false,target);
    solve(true,target);
}
