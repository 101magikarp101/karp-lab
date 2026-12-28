// Simultaneous C3 actions, fixed points on both sides.
// Interleave singleton and triple row orbits in descending degree order.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
struct Pattern {
    U mask,active,nonzero,ties,ascent,key;
};
vector<Pattern> pool[2][19];
U fixedMask,first,rows[18];
int fixedCols,triples;
long long nodes[19];

U shift3(U m) {
    return (m&fixedMask) | ((m&((first<<1)|first))<<1) | ((m>>2)&first);
}

void prepare() {
    for(U m=0;m<1u<<18;m++) {
        Pattern p{m,0,0,0,0,0};
        int last=0;
        for(int i=0;i<triples+fixedCols;i++) {
            U v=i<triples ? ((m>>(3*i))&7) : ((m>>(2*triples+i))&1);
            int w=popcount(v);
            if(i<triples && (w==1 || w==2)) {
                p.active|=1u<<i;
                if(v!=1 && v!=6) p.nonzero|=1u<<i;
            }
            p.key=4*p.key+w;
            if(i && i!=triples) {
                if(w>last) p.ascent|=1u<<i;
                if(w==last) p.ties|=1u<<i;
            }
            last=w;
        }
        int d=popcount(m);
        if(!p.active) pool[0][d].push_back(p);
        if(!(p.nonzero&(p.active&-p.active))) pool[1][d].push_back(p);
    }
    for(auto &a:pool) for(auto &b:a)
        sort(b.begin(),b.end(),[](auto x,auto y){return x.key>y.key;});
}

bool valid(int n,int size,U m) {
    rows[n]=m;
    if(size==3) rows[n+2]=shift3(rows[n+1]=shift3(m));
    for(int i=n+size-1;i>=1;i--) if(i!=n) {
        U a=m&rows[i];
        for(int j=i-1;j>=0;j--) if(j!=n) {
            U b=a&rows[j];
            if(popcount(b)>11) return false;
            if(popcount(b)<4) continue;
            for(int k=j-1;k>=0;k--) if(k!=n && popcount(b&rows[k])>3) return false;
        }
    }
    return true;
}

void rec(int n,int fixed,int total,int high,int prev,U key,U ties,U seen,bool empty) {
    nodes[n]++;
    if(n==18) {
        if(total) abort();
        for(U m:rows) cout<<bitset<18>(m)<<endl;
        exit(0);
    }
    for(int d=min(high,total);d*(18-n)>=total;--d) for(int size:{1,3}) {
        if(size==1 && (!fixed || (d==high && prev==3))) continue;
        if(size==3 && (fixed+n==18 || 3*d>total)) continue;
        int nf=fixed-(size==1);
        if(empty && d*(18-n-fixed)+min(3*(d/3),3*triples)*fixed<total) continue;
        if(!nf && (total-d*size)%3) continue;
        for(const auto &p:pool[size/2][d]) {
            if(d==high && size==prev && p.key>key) continue;
            if(ties&p.ascent) continue;
            if(size==1 && empty && (p.mask&fixedMask)) continue;
            U old=seen&p.active;
            if((p.nonzero&~seen) || (p.nonzero&(old&-old))) continue;
            if(!valid(n,size,p.mask)) continue;
            rec(n+size,nf,total-d*size,d,size,p.key,ties&p.ties,seen|p.active,empty);
        }
    }
}

int main(int argc,char **argv) {
    if(argc!=3) return 2;
    int f=atoi(argv[1]);
    fixedCols=atoi(argv[2]);
    if(f<3 || f>18 || f%3 || fixedCols<3 || fixedCols>9 || fixedCols%3) return 2;
    triples=6-fixedCols/3;
    fixedMask=((1u<<fixedCols)-1)<<(3*triples);
    for(int i=0;i<triples;i++) first|=1u<<(3*i);
    prepare();
    for(int target:{198,197}) {
        fill(nodes,nodes+19,0);
        rec(0,f,target,18,0,0,~0u,0,target==198);
        cerr<<f<<" "<<fixedCols<<" "<<target<<" |";
        for(auto v:nodes) cerr<<" "<<v;
        cerr<<endl;
    }
}
