// Exact lift of C3 quotients, regular action on six triples each side.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <bit>
#include <bitset>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
using Pattern=array<int,6>;
struct Choice {
    U mask;
    int nonzero;
};
struct Family {
    Pattern k;
    int active;
    vector<Choice> lifts;
};
vector<Family> types, pool[19];
int degree[6],maxdeg;
U rows[18];
Pattern sumcol{},full{};
int order[6];
long long nodes[7];
U shift3(U m) {
    constexpr U first=0111111;
    return ((m&~(first<<2))<<1) | ((m>>2)&first);
}

void generate(Pattern &k,int pos,int left,int threes) {
    int cap=(18*maxdeg+45-198)/(maxdeg-3)/3;
    if(pos<6) {
        for(int v=3;v>=0;--v) {
            if(v>left || left-v>3*(5-pos) || (v==3 && threes>=cap)) continue;
            k[pos]=v;
            generate(k,pos+1,left-v,threes+(v==3));
        }
    } else if(!left) {
        Family f{k,0,{}};
        int size=1;
        for(int j=0;j<6;j++) if(k[j]==1 || k[j]==2) {
            size*=3;
            f.active|=1<<j;
        }
        for(int t=0;t<size;t++) {
            int x=t, nz=0;
            U m=0;
            for(int j=0;j<6;j++) {
                U v=k[j]==3 ? 7 : 0;
                if((f.active>>j)&1) {
                    if(x%3) nz|=1<<j;
                    v=1u<<(x%3);
                    if(k[j]==2) v^=7;
                    x/=3;
                }
                m|=v<<(3*j);
            }
            f.lifts.push_back({m,nz});
        }
        types.push_back(move(f));
    }
}

// Any obstruction involving the new orbit can be translated to include its first row.
bool valid(int d,U m) {
    int n=3*d;
    rows[n+2]=shift3(rows[n+1]=shift3(rows[n]=m));
    for(int i=n+2;i>=0;--i) if(i!=n) {
        U a=m&rows[i];
        for(int j=i-1;j>=0;--j) if(j!=n) {
            U b=a&rows[j];
            if((maxdeg-3)*popcount(b)>18*maxdeg+45-198) return false;
            if(popcount(b)<4) continue;
            for(int l=j-1;l>=0;--l) if(l!=n && popcount(b&rows[l])>3) return false;
        }
    }
    return true;
}

void rec(int d,int ties,int seen,int total) {
    nodes[d]++;
    if(d==6) {
        for(auto m:rows) cout<<bitset<18>(m)<<endl;
        exit(0);
    }
    int cap=(18*maxdeg+45-198)/(maxdeg-3)/3;
    int hi=d ? degree[d-1] : maxdeg;
    for(int w=min(hi,total);w*(6-d)>=total && (d || w==maxdeg);--w) {
        degree[d]=w;
        const auto &types=pool[w];
        for(int i=(d && w==hi)?order[d-1]:0;i<int(types.size());i++) {
            const auto &f=types[i];
            int next=ties;
            bool ok=true;
            for(int j=0;j<6;j++) {
                int v=f.k[j], s=sumcol[j]+v;
                if(s>maxdeg || full[j]+(v==3)>cap ||
                   s+2*(5-d)+min(5-d,cap-full[j]-(v==3))<66-5*maxdeg) {ok=false;break;}
                if(j && ((ties>>j)&1)) {
                    if(v>f.k[j-1]) {ok=false;break;}
                    if(v<f.k[j-1]) next^=1<<j;
                }
            }
            if(!ok) continue;
            order[d]=i;
            for(int j=0;j<6;j++) {
                sumcol[j]+=f.k[j];
                full[j]+=f.k[j]==3;
            }
            int old=f.active&seen;
            int zero=(f.active&~seen)|(old&-old);
            for(auto [m,nz]:f.lifts) if(!(nz&zero) && valid(d,m))
                rec(d+1,next,seen|f.active,total-w);
            for(int j=0;j<6;j++) {
                sumcol[j]-=f.k[j];
                full[j]-=f.k[j]==3;
            }
            if(!d) {
                cerr<<i;
                for(auto v:nodes) cerr<<" "<<v;
                cerr<<endl;
            }
        }
    }
}
int main(int argc,char **argv) {
    maxdeg=argc==2 ? atoi(argv[1]) : 11;
    if(maxdeg<11 || maxdeg>18) return 2;
    Pattern k;
    for(int i=0;i<=maxdeg;i++) {
        generate(k,0,i,0);
        pool[i].swap(types);
    }
    rec(0,62,0,66);
    cerr<<"total";
    for(auto v:nodes) cerr<<" "<<v;
    cerr<<endl;
}
