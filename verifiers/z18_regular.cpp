// Independent minimum-ten search: no distinguished column.
// Choose the sevens greedily by their intersections with earlier rows.
#include <algorithm>
#include <bit>
#include <bitset>
#include <iostream>
#include <vector>
using namespace std;
using Set=bitset<792>;
unsigned row[17],seven[792];
Set takes[12],contains[4096],allowed[4096],prefix[4096];
long long nodes[18];
int hits[12];

bool solve(int n,Set pool,unsigned ties) {
    nodes[n]++;
    int left=17-n,excess=0;
    for(int j=0;j<12;j++) {
        excess+=max(0,hits[j]-10);
        if(hits[j]+left<10 || excess>1) return false;
        if(hits[j]+left==10) pool&=takes[j];
    }
    if(!left) return true;
    if(pool.count()<left) return false;
    if(n>=7) for(int j=0;j<12;j++)
        if((pool&takes[j]).count()+hits[j]<10) return false;
    Set choices=pool&prefix[ties];
    // Equal overlaps can be chosen in either order. Break only
    // strict comparisons, using a stable grouping of the candidates.
    vector<int> ids;
    for(int k=pool._Find_first();k<792;k=pool._Find_next(k)) ids.push_back(k);
    auto cmp=[&](int i,int j) {
        for(int r=0;r<n;r++) {
            int d=popcount(row[r]&seven[i])-popcount(row[r]&seven[j]);
            if(d) return d>0;
        }
        return false;
    };
    sort(ids.begin(),ids.end(),cmp);
    int earlier=0;
    for(int i=0;i<int(ids.size());i++) {
        int k=ids[i];
        if(!choices[k]) continue;
        while(earlier<i && cmp(ids[earlier],k)) pool.reset(ids[earlier++]);
        if(pool.count()<left) break;
        unsigned m=seven[k];
        Set next=pool&allowed[m];
        for(int r=0;r<n;r++) next&=~contains[m&row[r]];
        row[n]=m;
        for(int j=0;j<12;j++) hits[j]+=m>>j&1;
        if(solve(n+1,next,ties&~(m^(m<<1)))) return true;
        for(int j=0;j<12;j++) hits[j]-=m>>j&1;
    }
    return false;
}
int main(int argc,char**argv) {
    if(argc!=2) return 2;
    int q=stoi(argv[1]);
    if(q!=4 && q!=5) return 2;
    int k=0;
    for(unsigned m=0;m<4096;m++) if(popcount(m)==7) {
        seven[k]=m;
        for(int j=0;j<12;j++) if(m>>j&1) takes[j].set(k);
        for(unsigned x=0;x<4096;x++) {
            if(popcount(x&m)>=4) contains[x].set(k);
            if(popcount(x&m)<=5) allowed[x].set(k);
            if(!(x&m&~(m<<1))) prefix[x].set(k);
        }
        k++;
    }
    row[0]=255;
    row[1]=((1u<<q)-1)|(((1u<<(8-q))-1)<<8);
    unsigned ties=4094;
    for(int i=0;i<2;i++) {
        for(int j=0;j<12;j++) hits[j]+=row[i]>>j&1;
        ties&=~(row[i]^(row[i]<<1));
    }
    bool found=solve(2,allowed[row[0]]&allowed[row[1]]&~contains[row[0]&row[1]],ties);
    if(found) for(auto m:row) cout<<m<<" ";
    cout<<q<<" "<<(found?"found":"excluded")<<" |";
    for(auto v:nodes) cout<<" "<<v;
    cout<<endl;
}
