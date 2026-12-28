// Unmarked columns. Choose the first eight as low bits, then sort by
// degree, intersection with that eight and mask. Limit four-set uses.
#include <algorithm>
#include <bit>
#include <bitset>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
using Set=bitset<4096>;
Set group[9],orderMask[4096],avoid[4096],contain[12],after[4096];
U row[17];
int degree[17],used[4096],occ[4096],hits[12];
vector<U> fours[4096],triples[4096];
long long visits[18];
bool add(int i,int need) {
    if(!need) return true;
    if(i<need) return false;
    --i;
    if(add(i,need)) return true;
    for(U t:triples[row[i]]) if(occ[t]==3) return false;
    for(U t:triples[row[i]]) occ[t]++;
    bool found=add(i,need-1);
    for(U t:triples[row[i]]) occ[t]--;
    return found;
}
bool visit(int n,U ties,const Set& pool) {
    visits[n]++;
    if(n==17) return add(17,12);
    int d=degree[n];
    Set possible=pool&group[d];
    for(int j=0;j<12;j++) {
        if(hits[j]>10 || hits[j]+17-n<10) return false;
        if(hits[j]==10) possible&=~contain[j];
        if(hits[j]+17-n==10) possible&=contain[j];
    }
    if(n>=7) {
        int end=n;
        while(end<17 && degree[end]==d) end++;
        if(possible.count()<end-n) return false;
    }
    possible&=orderMask[ties];
    for(U m=possible._Find_first();m<4096;m=possible._Find_next(m)) {
        row[n]=m;
        Set next=pool&after[m];
        for(U f:fours[m]) if(++used[f]==2) next&=avoid[f];
        for(int j=0;j<12;j++) hits[j]+=m>>j&1;
        if(visit(n+1,ties&~(m^(m<<1)),next)) return true;
        for(int j=0;j<12;j++) hits[j]-=m>>j&1;
        for(U f:fours[m]) used[f]--;
    }
    return false;
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    int q=stoi(argv[1]);
    if(q<1 || q>9) return 2;
    for(int i=0;i<17;i++) degree[i]=i<q?8:i<18-q?7:6;
    for(U m=0;m<4096;m++) {
        int d=popcount(m);
        if(d<6 || d>8) continue;
        group[d].set(m);
        for(int j=0;j<12;j++) if(m>>j&1) contain[j].set(m);
        for(U f=m;f;f=(f-1)&m) {
            if(popcount(f)==4) fours[m].push_back(f);
            if(popcount(f)==3) triples[m].push_back(f);
        }
        for(U x=0;x<4096;x++) {
            if(!(x&m&~(m<<1))) orderMask[x].set(m);
            if((m&x)!=x) avoid[x].set(m);
            int diff=popcount(m&255)-popcount(x&255);
            if(popcount(m&x)<=5 && (d<popcount(x) ||
               (d==popcount(x) && (diff<0 || (!diff && m>x))))) after[x].set(m);
        }
    }
    bool found=visit(0,4094,Set{}.set());
    if(found) for(auto x:row) cout<<x<<" ";
    cout<<q<<(found?" possible":" excluded")<<" |";
    for(auto x:visits) cout<<" "<<x;
    cout<<endl;
}
