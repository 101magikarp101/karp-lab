// Three regular orbits, and the three distinct transitive pairs on each side.
#include "z18_B_join.hpp"
#include <array>
using Triple = array<int,3>;

int character(int i,int g) { return popcount(U((i+1)&g))%2; }
U act(U m,int g) {
    U v=0;
    for(int i=0;i<6;i++) if((m>>i)&1) v|=1u<<(i^character(i/2,g));
    for(int i=6;i<18;i++) if((m>>i)&1) v|=1u<<(6+((i-6)^g));
    return v;
}
vector<U> fours;
vector<Row> rows[19];
U pairs6[6], path[3];
long long nodes[6];
int target,limit6;

bool encode(State &s,const U *a,int n) {
    for(size_t i=0;i<fours.size();i++) {
        int c=0;
        for(int j=0;j<n;j++) c+=((a[j]&fours[i])==fours[i]);
        if(c>3) return false;
        for(int j=0;j<c;j++) s.a[i/64][j]|=1ull<<(i%64);
    }
    return true;
}

void search(const State &s,int depth,int total,int high,int used) {
    nodes[depth+2]++;
    if(depth==3) {
        for(U r:pairs6) cout<<bitset<18>(r)<<endl;
        for(U r:path) for(int g=0;g<4;g++) cout<<bitset<18>(act(r,g))<<endl;
        if(target==198) exit(0);
        return;
    }
    for(int d=min(total,high);d*(3-depth)>=total;--d) {
        for(auto &r:rows[d]) {
            if(depth && d==high && r.mask<path[depth-1]) continue;
            int v=used+popcount(r.mask&63);
            if(v>limit6) continue;
            State next;
            if(!join(s,r.s,&next)) continue;
            path[depth]=r.mask;
            search(next,depth+1,total-d,d,v);
        }
    }
}

// Each regular column orbit is represented by its first six entries.
// Choose the least translate, then sort the three orbits.
int canon[64];
Triple minimize(Triple a) {
    for(auto &x:a) x=canon[x];
    sort(a.begin(),a.end());
    return a;
}

bool minimal(Triple a) {
    Triple p={0,1,2};
    do {
        for(int flip=0;flip<8;flip++) {
            Triple b={};
            for(int j=0;j<3;j++) for(int i=0;i<6;i++)
                if((a[j]>>i)&1) b[j]|=1<<(2*p[i/2]+((i&1)^((flip>>(i/2))&1)));
            if(minimize(b)<a) return false;
        }
    } while(next_permutation(p.begin(),p.end()));
    return true;
}

void complete(Triple a) {
    limit6=0;
    for(int j=0;j<3;j++) limit6+=popcount(U(a[j]));
    U base[6]={};
    for(int j=0;j<3;j++) for(int g=0;g<4;g++) {
        U col=act(a[j],g);
        for(int i=0;i<6;i++) if((col>>i)&1) base[i]|=1u<<(6+4*j+g);
    }
    // Each diagonal pair block is zero, a matching, or full.
    // Each off-diagonal block is zero or full.
    for(int diag=0;diag<27;diag++) for(int off=0;off<64;off++) {
        copy(base,base+6,pairs6);
        int h=diag,z=off;
        for(int i=0;i<3;i++,h/=3) for(int j=0;j<3;j++) {
            if(i==j) {
                for(int b=0;b<2;b++)
                    pairs6[2*i+b]|=(h%3==2 ? 3u : (h%3)<<b)<<(2*j);
            } else {
                if(z&1) for(int b=0;b<2;b++) pairs6[2*i+b]|=3u<<(2*j);
                z>>=1;
            }
        }
        int w=0;
        for(U r:pairs6) w+=popcount(r);
        // Only diagonal blocks admit orbits of length two.
        int goal=target;
        if((goal-w)%4) {
            if(diag!=0) continue;
            goal+=2;
        }
        nodes[0]++;
        State start;
        if(!encode(start,pairs6,6)) continue;
        nodes[1]++;
        search(start,0,(goal-w)/4,18,0);
    }
}

int main(int argc,char **argv) {
    target=argc==2 ? atoi(argv[1]) : 198;
    if(target!=196 && target!=198) return 2;
    for(int i=0;i<64;i++) {
        canon[i]=i;
        for(int g=1;g<4;g++) canon[i]=min(canon[i],int(act(i,g)));
    }
    for(U i=0;i<1u<<18;i++) if(popcount(i)==4 &&
        i<=act(i,1) && i<=act(i,2) && i<=act(i,3)) fours.push_back(i);
    if(fours.size()>64*N) abort();
    for(U i=0;i<1u<<18;i++) {
        U a[]={i,act(i,1),act(i,2),act(i,3)};
        if(*min_element(a,a+4)!=i) continue;
        Row r{i,{}};
        if(encode(r.s,a,4)) rows[popcount(i)].push_back(r);
    }
    for(int i=0;i<64;i++) for(int j=i;j<64;j++) for(int k=j;k<64;k++) {
        Triple a={i,j,k};
        if(minimize(a)!=a || !minimal(a)) continue;
        complete(a);
        cerr<<i<<" "<<j<<" "<<k<<" |";
        for(auto v:nodes) cerr<<" "<<v;
        cerr<<endl;
    }
}
