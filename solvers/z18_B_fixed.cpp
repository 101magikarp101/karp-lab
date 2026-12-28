// C3 with three fixed rows and columns. Each side has five moving triples.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
using Signature=array<int,8>;
struct Choice { U mask; int nz; };
struct Family {
    U mask, two, three;
    int fixed,degree,active,descent,ties;
    vector<Choice> choices;
};
vector<Family> families;
vector<const Family*> pool[19];
U rows[18];
long long nodes[6];
const Family *path[5];
int strip, corner;
U shift3(U m) {
    constexpr U first=0111110;
    return ((m&~((first<<2)|7u))<<1) | ((m>>2)&first) | (m&7u);
}

void prepare() {
    // Base-four digits specify a block weight. Choose the exceptional
    // entry's phase in each nonconstant block.
    for(int code=0;code<8192;code++) {
        Family f{};
        f.mask=code&7;
        f.fixed=f.degree=popcount(f.mask);
        int size=1;
        for(int i=0;i<5;i++) {
            int v=(code>>(3+2*i))&3;
            f.degree+=v;
            if(v==1 || v==2) {
                size*=3;
                f.active|=1<<i;
            }
            if(i) {
                int last=(code>>(1+2*i))&3;
                if(v==last) f.ties|=1<<i;
                if(v<last) f.descent|=1<<i;
            }
        }
        for(int t=0;t<size;t++) {
            int x=t, nz=0;
            U m=code&7;
            for(int i=0;i<5;i++) {
                int v=(code>>(3+2*i))&3;
                U z=v==3 ? 7 : 0;
                if((f.active>>i)&1) {
                    if(x%3) nz|=1<<i;
                    z=1u<<(x%3);
                    if(v==2) z^=7;
                    x/=3;
                }
                m|=z<<(3+3*i);
            }
            f.choices.push_back({m,nz});
        }
        f.mask=f.choices.front().mask;
        f.two=f.mask&shift3(f.mask);
        f.three=f.two&shift3(shift3(f.mask));
        if(popcount(f.three)<=11) families.push_back(move(f));
    }
    // Lexicographic by block weights (low digit first), then by fixed mask.
    auto key=[](const Family &x) {
        int k=0;
        for(int i=3;i<18;i+=3) k=4*k+popcount((x.mask>>i)&7);
        return 8*k+int(x.mask&7);
    };
    sort(families.begin(),families.end(),[&](auto &a,auto &b){return key(a)<key(b);});
}

bool valid(int d,U m) {
    int n=3+3*d;
    rows[n]=m;
    rows[n+1]=shift3(m);
    rows[n+2]=shift3(rows[n+1]);
    // Include row n by translating any new obstruction.
    for(int i=n+2;i>=3;i--) if(i!=n) {
        U a=m&rows[i];
        for(int j=i-1;j>=1;j--) if(j!=n) {
            U b=a&rows[j];
            if(popcount(b)<4) continue;
            for(int l=j-1;l>=0;l--) if(l!=n && popcount(b&rows[l])>3) return false;
        }
    }
    return true;
}

void search(int d,int total,int high,int ties,int seen,int used) {
    nodes[d]++;
    if(d==5) {
        for(auto m:rows) cout<<bitset<18>(m)<<endl;
        exit(0);
    }
    for(int w=min(total,high); w*(5-d)>=total; --w) {
        for(auto f:pool[w]) {
            if((ties&f->descent) || used+f->fixed>strip) continue;
            if(d && w==high && f<path[d-1]) continue;
            path[d]=f;
            int old=f->active&seen;
            int zero=(f->active&~seen)|(old&-old);
            for(auto [m,nz]:f->choices) if(!(nz&zero) && valid(d,m))
                search(d+1,total-w,w,ties&f->ties,seen|f->active,used+f->fixed);
        }
    }
}

void solve(const Signature &a) {
    fill(rows,rows+3,0);
    for(int j=0;j<8;j++) for(int i=0;i<3;i++)
        if((a[j]>>i)&1) rows[i]|=j<3 ? (1u<<j) : (7u<<(3*j-6));
    int ties=0;
    for(int j=4;j<8;j++) if(a[j]==a[j-1]) ties|=1<<(j-3);
    U common=rows[0]&rows[1]&rows[2];
    if(popcount(common)>11) return;
    for(auto &v:pool) v.clear();
    for(auto &f:families) {
        if(f.fixed>strip || popcount(common&f.mask)>3) continue;
        bool ok=true;
        for(int i=0;i<3;i++) {
            if(popcount(rows[i]&f.three)>3 ||
               popcount(rows[i]&rows[(i+1)%3]&f.two)>3) ok=false;
        }
        if(ok) pool[f.degree].push_back(&f);
    }
    search(0,(198-corner)/3-strip,18,ties,0,0);
}

bool canonical(const Signature &a) {
    array<int,3> p={0,1,2};
    while(next_permutation(p.begin(),p.end())) {
        Signature b{};
        for(int j=0;j<8;j++) for(int i=0;i<3;i++)
            if((a[j]>>i)&1) b[j]|=1<<p[i];
        sort(b.begin(),b.begin()+3);
        sort(b.begin()+3,b.end());
        if(b<a) return false;
    }
    return true;
}
void enumerate(Signature &a,int j,int count) {
    if(j==3) {
        if(count!=corner) return;
        count=0;
    }
    if(j==8) {
        if(count==strip && canonical(a)) solve(a);
        return;
    }
    for(int v=(j==0||j==3)?0:a[j-1];v<8;v++) {
        a[j]=v;
        enumerate(a,j+1,count+popcount(U(v)));
    }
}
int main(int argc,char **argv) {
    if(argc!=3) return 2;
    corner=atoi(argv[1]);
    strip=atoi(argv[2]);
    prepare();
    Signature a;
    enumerate(a,0,0);
    cerr<<corner<<" "<<strip;
    for(auto v:nodes) cerr<<" "<<v;
    cerr<<endl;
}
