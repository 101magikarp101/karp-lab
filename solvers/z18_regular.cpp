// 17 by 12, weight 121, minimum column ten. The unique 11-column
// is bit zero. Row degrees 8,8,7,...,7. No pair overlaps in six.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
using Bits=array<unsigned long long,13>;
vector<U> seven,eight;
Bits ok[4096],canonical[4096],contains[12];
U rows[17];
int rem[12];
long long nodes[18];
int branch=0,selected=0;
void restrictTo(Bits& b,const Bits& mask) {
    for(int i=0;i<13;i++) b[i]&=mask[i];
}
bool visit(int n,U ties,Bits pool,int start) {
    nodes[n]++;
    if(n==2) {
        ++branch;
        if(selected && selected!=branch) return false;
        cerr<<"branch "<<branch<<" "<<rows[0]<<" "<<rows[1]<<endl;
    }
    if(n==17) return true;
    for(int j=0;j<12;j++) {
        if(rem[j]<0 || rem[j]>17-n) return false;
        if(n>=2 && rem[j]==17-n) restrictTo(pool,contains[j]);
    }
    // Each remaining row must be distinct. Check that enough unused
    // masks remain, even ignoring symmetry and pairwise compatibility.
    if(n>=8) {
        for(int i=0;i<start/64;i++) pool[i]=0;
        pool[start/64]&=~0ULL<<(start%64);
        int count=0;
        for(auto w:pool) count+=popcount(w);
        if(count<17-n) return false;
        if(count<60) for(int j=0;j<12;j++) {
            int hits=0;
            for(int i=0;i<13;i++) hits+=popcount(pool[i]&contains[j][i]);
            if(hits<rem[j] || count-hits<17-n-rem[j]) return false;
        }
    }
    auto place=[&](U m,int next) {
        rows[n]=m;
        Bits b=pool;
        restrictTo(b,ok[m]);
        for(int i=0;i<n;i++) {
            U x=rows[i]&m;
            if(popcount(x)>5) return false;
            if(popcount(x)>=4) restrictTo(b,ok[x]);
        }
        for(int j=0;j<12;j++) rem[j]-=(m>>j)&1;
        if(visit(n+1,ties&~(m^(m<<1)),b,next)) return true;
        for(int j=0;j<12;j++) rem[j]+=(m>>j)&1;
        return false;
    };
    if(n<2) {
        for(U m:eight) if(!(ties&m&~(m<<1)) && (!n || m>=rows[0]))
            if(place(m,0)) return true;
    } else {
        for(int i=start/64;i<13;i++) {
            auto word=pool[i]&canonical[ties][i];
            if(i==start/64) word&=~0ULL<<(start%64);
            for(;word;word&=word-1) {
                int k=64*i+countr_zero(word);
                if(place(seven[k],k+1)) return true;
            }
        }
    }
    return false;
}
int main(int argc,char** argv) {
    if(argc>2) return 2;
    if(argc==2) {
        selected=stoi(argv[1]);
        if(selected<1 || selected>7) return 2;
    }
    for(U m=0;m<4096;m++) {
        if(popcount(m)==7) seven.push_back(m);
        if(popcount(m)==8) eight.push_back(m);
    }
    for(int i=0;i<int(seven.size());i++) {
        U x=seven[i];
        auto bit=1ULL<<(i%64);
        for(U m=0;m<4096;m++) {
            if(popcount(x&m)<(popcount(m)>=7?6:4)) ok[m][i/64]|=bit;
            if(!(m&x&~(x<<1))) canonical[m][i/64]|=bit;
        }
        for(int j=0;j<12;j++) if(x>>j&1) contains[j][i/64]|=bit;
    }
    fill(rem,rem+12,10);
    rem[0]++;
    bool found=visit(0,4092,ok[0],0);
    if(!found && branch!=7) return 3;
    if(selected) cout<<"branch "<<selected<<" ";
    if(found) for(auto x:rows) cout<<x<<" ";
    cout<<(found?"found":"excluded")<<" |";
    for(auto c:nodes) cout<<" "<<c;
    cout<<endl;
}
