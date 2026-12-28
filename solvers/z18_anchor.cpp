// Weighted outside-column packing, width 10 or compile with -DELEVEN.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
#ifdef ELEVEN
constexpr int width=11, maxLoad=112, previous=106;
#else
constexpr int width=10, maxLoad=105, previous=100;
#endif
constexpr int limit=1<<width;
constexpr int words=width==10?4:8;
using Set=array<unsigned long long,words>;
using Pool=array<Set,width+1>;
vector<U> masks[width+1],options;
Pool avoid4[limit],canon[limit];
U rows[17],cols[width],blocked[17][17][17];
long long nodes[18],passed;
int need,first,floorRow;

bool pack(int n,int left,int slots) {
    if(left<=0) return true;
    if(!slots) return false;
    for(int i=n-1;i>=0;i--) {
        int gain=popcount(options[i])-10;
        if(gain*slots<left) break;
        if(gain>=left) return true;

        vector<U> save;
        for(int j=0;j<=i;j++) {
            U common=options[i]&options[j];
            bool ok=true;
            for(int a=1;a<width && ok;a++) for(int b=0;b<a;b++)
                if(popcount(common&cols[a]&cols[b])>=4) {ok=false;break;}
            if(ok) save.push_back(options[j]);
        }
        int end=save.size();
        options.swap(save);
        bool found=pack(end,left-gain,slots-1);
        options.swap(save);
        if(found) return true;
    }
    return false;
}
void supports(U selected,U pool,int size) {
    if(size>=11) options.push_back(selected);
    while(pool && size+popcount(pool)>=11) {
        int i=countr_zero(pool);
        pool&=pool-1;
        U next=pool;
        for(U a=selected;a;a&=a-1)
        for(U b=a&(a-1);b;b&=b-1)
            next&=~blocked[countr_zero(a)][countr_zero(b)][i];
        if(size+1+popcount(next)>=11) supports(selected|(1u<<i),next,size+1);
    }
}
bool complete() {
    fill(cols,cols+width,0);
    for(int i=0;i<17;i++) for(int j=0;j<width;j++) cols[j]|=(rows[i]>>j&1)<<i;
    for(int i=0;i<17;i++) for(int j=i+1;j<17;j++)
    for(int k=j+1;k<17;k++) {
        U m=rows[i]&rows[j]&rows[k];
        blocked[i][j][k]=0;
        if(popcount(m)==3) {
            U common=131071;
            for(U x=m;x;x&=x-1) common&=cols[countr_zero(x)];
            blocked[i][j][k]=common;
        }
    }
    options.clear();
    supports(0,131071,0);
    if(options.empty()) return false;
    passed++;
    sort(options.begin(),options.end(),[](U a,U b){return popcount(a)<popcount(b);});
    return pack(options.size(),need,18-width);
}

bool visit(int n,int weight,int high,int start,U ties,const Pool& pool) {
    ++nodes[n];
    if(n==17) return complete();
    int left=17-n,low=(weight+left-1)/left;
    high=min(high,weight-floorRow*(left-1));
    if(!n && first) high=min(high,first),low=max(low,first);
    for(int d=high;d>=low;d--) {
        int begin=n && d==popcount(rows[n-1])?start:0;
        for(int w=begin/64;w<words;w++) {
            auto bits=pool[d][w]&canon[ties][d][w];
            if(w==begin/64) bits&=~0ULL<<(begin%64);
            for(;bits;bits&=bits-1) {
                int k=w*64+countr_zero(bits);
                U m=masks[d][k];
                rows[n]=m;
                Pool next;
                int upper=min(d,weight-d-floorRow*(left-2));
                for(int v=floorRow;v<=upper;v++) next[v]=pool[v];
                for(int i=0;i<n;i++) {
                    U common=m&rows[i];
                    if(popcount(common)<4) continue;
                    for(int v=floorRow;v<=upper;v++)
                    for(int j=0;j<words;j++) next[v][j]&=avoid4[common][v][j];
                }
                if(visit(n+1,weight-d,d,k,ties&~(m^(m<<1)),next)) return true;
            }
        }
    }
    return false;
}
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    int target=stoi(argv[1]);
    first=stoi(argv[2]);
    if((target!=maxLoad-1 && target!=maxLoad) || (first && (first<7 || first>width))) return 2;
    floorRow=width==10?4:target-previous;
    need=19+9*width-target;
    for(U m=0;m<limit;m++) {
        int d=popcount(m);
        if(d<floorRow) continue;
        int k=masks[d].size();
        masks[d].push_back(m);
        for(U t=0;t<limit;t++) {
            if(popcount(t&m)<4) avoid4[t][d][k/64]|=1ULL<<(k%64);
            if(!(t&m&~(m<<1))) canon[t][d][k/64]|=1ULL<<(k%64);
        }
    }
    bool found=visit(0,target,width,0,limit-2,avoid4[0]);
    if(found) for(auto m:rows) cout<<m<<" ";
    cout<<target<<" first "<<first<<(found?" possible":" excluded")<<" supports "<<passed<<" |";
    for(auto v:nodes) cout<<" "<<v;
    cout<<endl;
}
