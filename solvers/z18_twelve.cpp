// 17 by 12, all column sizes ten. Row sizes 6..8. Check whether a
// further column of size twelve can avoid all old column triples.
#include <array>
#include <bit>
#include <bitset>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
using Set=bitset<928>;
using Pool=array<Set,3>;
Pool legal[4096],canonical[4096],take[12];
vector<U> masks[3];
U row[17];
int rem[12],degree[17],countLeft[18][3];
long long nodes[18];
bool selectRows(int n,U chosen,int need) {
    if(!need) return true;
    for(int i=n-1;i>=need-1;i--) {
        bool valid=true;
        for(U a=chosen;a && valid;a&=a-1)
        for(U b=a&(a-1);b && valid;b&=b-1) {
            U m=row[i]&row[countr_zero(a)]&row[countr_zero(b)];
            if(popcount(m)<3) continue;
            for(U c=b&(b-1);c;c&=c-1)
                if((m&row[countr_zero(c)])==m) {valid=false;break;}
        }
        if(valid && selectRows(i,chosen|(1u<<i),need-1)) return true;
    }
    return false;
}
bool visit(int n,U ties,Pool pool) {
    nodes[n]++;
    if(n==17) return selectRows(17,0,12);
    int d=degree[n];
    for(int j=0;j<12;j++) {
        if(rem[j]<0 || rem[j]>17-n) return false;
        if(rem[j]==17-n)
            for(int k=0;k<=d;k++) pool[k]&=take[j][k];
    }
    if(n>=6) for(int k=0;k<=d;k++)
        if(pool[k].count()<countLeft[n][k]) return false;
    Set choices=pool[d]&canonical[ties][d];
    for(int i=choices._Find_first();i<928;i=choices._Find_next(i)) {
        U x=masks[d][i];
        row[n]=x;
        Pool next;
        for(int k=0;k<=d;k++) next[k]=pool[k]&legal[x][k];
        next[d]&=~(Set{}.set()>>(927-i));
        for(int j=0;j<n;j++) {
            U common=x&row[j];
            if(popcount(common)>=4)
                for(int k=0;k<=d;k++) next[k]&=legal[common][k];
        }
        for(int j=0;j<12;j++) rem[j]-=x>>j&1;
        if(visit(n+1,ties&~(x^(x<<1)),next)) return true;
        for(int j=0;j<12;j++) rem[j]+=x>>j&1;
    }
    return false;
}
int main(int argc,char**argv) {
    if(argc!=2) return 2;
    int q=stoi(argv[1]);
    if(q<1 || q>9) return 2;
    for(int i=0;i<17;i++) {
        degree[i]=i<q?2:i<18-q?1:0;
        for(int j=0;j<=i;j++) countLeft[j][degree[i]]++;
    }
    for(U m=0;m<4096;m++) {
        int d=popcount(m)-6;
        if(d<0 || d>2) continue;
        int k=masks[d].size();
        masks[d].push_back(m);
        for(U x=0;x<4096;x++) {
            if(popcount(x&m)<(popcount(x)>=6?6:4)) legal[x][d].set(k);
            if(!(x&m&~(m<<1))) canonical[x][d].set(k);
        }
        for(int j=0;j<12;j++) if(m>>j&1) take[j][d].set(k);
    }
    fill(rem,rem+12,10);
    bool found=visit(0,4094,legal[0]);
    if(found) for(auto m:row) cout<<m<<" ";
    cout<<q<<(found?" possible":" excluded")<<" |";
    for(auto v:nodes) cout<<" "<<v;
    cout<<endl;
}
