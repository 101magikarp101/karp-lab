// Weighted outside-column packing, width 10 or compile with -DELEVEN.
#include <algorithm>
#include <bit>
#include <bitset>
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
using Masks=bitset<limit>;
Masks degreeSet[width+1],covers[limit],ordered[limit];
vector<int> fours[limit],triples[limit];
int used[limit],hits[limit],target,fixedDegree;
U row[17];
long long nodes[18],live;
vector<U> columns;

void choose(int i,U subset,int n) {
    if(n+17-i<11) return;
    if(i==17) {columns.push_back(subset);return;}
    choose(i+1,subset,n);
    for(int t:triples[row[i]]) if(hits[t]>=3) return;
    for(int t:triples[row[i]]) hits[t]++;
    choose(i+1,subset|(1u<<i),n+1);
    for(int t:triples[row[i]]) hits[t]--;
}
bool compatible(U m) {
    for(U a=m;a;a&=a-1)
    for(U b=a&(a-1);b;b&=b-1)
    for(U c=b&(b-1);c;c&=c-1) {
        U common=row[countr_zero(a)]&row[countr_zero(b)]&row[countr_zero(c)];
        if(popcount(common)<2) continue;
        for(U d=c&(c-1);d;d&=d-1)
            if(popcount(common&row[countr_zero(d)])>=2) return false;
    }
    return true;
}
U chosen[8];
bool pack(int index,int count,int excess) {
    if(excess>=19+9*width-target) return true;
    if(count==18-width) return false;
    for(int i=index;i<int(columns.size());i++) {
        U x=columns[i];
        bool ok=true;
        for(int j=0;j<count;j++)
            if(!compatible(chosen[j]&x)) {ok=false;break;}
        if(!ok) continue;
        chosen[count]=x;
        if(pack(i,count+1,excess+popcount(x)-10)) return true;
    }
    return false;
}

bool visit(int n,int left,int upper,U ties,const Masks& available) {
    nodes[n]++;
    if(n==17) {
        columns.clear();
        choose(0,0,0);
        if(columns.empty()) return false;
        live++;
        return pack(0,0,0);
    }
    // Sort by size, then decreasing overlap with the first row,
    // then increasing mask. Permuting identical columns preserves overlap.
    int minRow=target-previous;
    int high=min(upper,left-(16-n)*minRow);
    for(int d=high;d*(17-n)>=left;--d) {
        if(n==0 && fixedDegree && d!=fixedDegree) continue;
        Masks choices=degreeSet[d]&available&ordered[ties];
        for(U x=choices._Find_first();x<limit;x=choices._Find_next(x)) {
            if(n>=2 && d==upper) {
                int delta=popcount(x&row[0])-popcount(row[n-1]&row[0]);
                if(delta>0 || (!delta && x<row[n-1])) continue;
            }
            Masks future=available;
            for(int f:fours[x]) if(++used[f]==2) future&=~covers[f];
            row[n]=x;
            if(visit(n+1,left-d,d,ties&~(x^(x<<1)),future)) return true;
            for(int f:fours[x]) used[f]--;
        }
    }
    return false;
}
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    target=stoi(argv[1]); fixedDegree=stoi(argv[2]);
    if((target!=maxLoad-1 && target!=maxLoad) ||
       (fixedDegree && (fixedDegree<7 || fixedDegree>width))) return 2;
    for(U x=0;x<limit;x++) {
        degreeSet[popcount(x)].set(x);
        for(U f=x;f;f=(f-1)&x) {
            if(popcount(f)==4) {fours[x].push_back(f);covers[f].set(x);}
            if(popcount(f)==3) triples[x].push_back(f);
        }
        for(U t=0;t<limit;t++) if(!(x&t&~(x<<1))) ordered[t].set(x);
    }
    bool found=visit(0,target,width,limit-2,Masks{}.set());
    if(found) for(auto m:row) cout<<m<<" ";
    cout<<target<<" first "<<fixedDegree<<(found?" possible":" excluded")<<" supports "<<live<<" |";
    for(auto v:nodes) cout<<" "<<v;
    cout<<endl;
}
