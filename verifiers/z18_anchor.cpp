// Weighted outside-column packing, width 10 or compile with -DELEVEN.
#include <algorithm>
#include <bit>
#include <bitset>
#include <iostream>
#include <vector>
#include <string_view>
using namespace std;
using U=unsigned;
#if defined(TWELVE)
constexpr int width=12, maxLoad=119, previous=114;
#elif defined(ELEVEN)
constexpr int width=11, maxLoad=112, previous=106;
#else
constexpr int width=10, maxLoad=105, previous=100;
#endif
constexpr int limit=1<<width;
using Masks=bitset<limit>;
Masks degreeSet[width+1],covers[limit],ordered[limit];
vector<int> fours[limit];
using Triples=bitset<width*(width-1)*(width-2)/6>;
Triples triples[limit];
int used[limit],target,fixedDegree,edgeTarget,minColumn;
int columnCounts[width];
U row[17];
long long nodes[18],live,packed;
bool listCores;
vector<U> columns;

// Triples contained in at least one, two and three selected rows.
// Assign the last row of the selection next, skipping all later rows.
void choose(int i,U subset,int n,const Triples& once,const Triples& twice,const Triples& thrice) {
    if(n>=11) columns.push_back(subset);
    while(n+i>=11 && i>0) {
        const auto& t=triples[row[--i]];
        if((t&thrice).none())
            choose(i,subset|(1u<<i),n+1,once|t,twice|(once&t),thrice|(twice&t));
    }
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
    if(excess>=edgeTarget-180+9*width-target) return true;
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

// When the largest size is seven at weight 111 there are at most
// thirteen sevens. Encode their sorted pair overlaps by base-16 counts.
long long score[17];
bool bestFirst(int n,U x) {
    score[n]=0;
    for(int i=0;i<n;i++) {
        auto value=1LL<<(4*popcount(x&row[i]));
        score[n]+=value;
        score[i]+=value;
    }
    return *max_element(score,score+n+1)==score[0];
}
void undo(int n,U x) {
    for(int i=0;i<n;i++) score[i]-=1LL<<(4*popcount(x&row[i]));
}

bool visit(int n,int left,int upper,U ties,const Masks& available) {
    nodes[n]++;
    U required=0;
    if(minColumn) {
        int deficit=0;
        for(int j=0;j<width;++j) {
            int needHere=minColumn-columnCounts[j];
            if(needHere>17-n) return false;
            if(needHere==17-n) required|=1u<<j;
            deficit+=max(0,needHere);
        }
        if(deficit>left) return false;
    }
    if(n==17) {
        columns.clear();
        choose(17,0,0,{},{},{});
        if(columns.empty()) return false;
        live++;
        if (!pack(0,0,0)) return false;
        if (!listCores) return true;
        ++packed;
        for (int i=0;i<17;++i) cout<<row[i]<<(i==16?'\n':' ');
        return false;
    }
    // Sort by size, then decreasing overlap with the first row,
    // then increasing mask. Permuting identical columns preserves overlap.
    int minRow=target-previous;
    int high=min(upper,left-(16-n)*minRow);
    for(int d=high;d*(17-n)>=left;--d) {
        if(n==0 && fixedDegree && d!=fixedDegree) continue;
        Masks choices=degreeSet[d]&available&ordered[ties];
        for(U x=choices._Find_first();x<limit;x=choices._Find_next(x)) {
            if((x&required)!=required) continue;
            if(n>=2 && d==upper) {
                int delta=popcount(x&row[0])-popcount(row[n-1]&row[0]);
                if(delta>0 || (!delta && x<row[n-1])) continue;
            }
            bool pivot=target==111 && fixedDegree==7 && d==7;
            if(pivot && !bestFirst(n,x)) {
                undo(n,x);
                continue;
            }
            Masks future=available;
            for(int f:fours[x]) if(++used[f]==2) future&=~covers[f];
            row[n]=x;
            if(minColumn)
                for(U bits=x;bits;bits&=bits-1) ++columnCounts[countr_zero(bits)];
            if(visit(n+1,left-d,d,ties&~(x^(x<<1)),future)) return true;
            if(minColumn)
                for(U bits=x;bits;bits&=bits-1) --columnCounts[countr_zero(bits)];
            for(int f:fours[x]) used[f]--;
            if(pivot) undo(n,x);
        }
    }
    return false;
}
int main(int argc,char** argv) {
    while(argc>3) {
        if(string_view(argv[argc-1])=="--list-cores") {
            listCores=true;
            --argc;
        } else if(argc>=5 && string_view(argv[argc-2])=="--min-column") {
            minColumn=stoi(argv[argc-1]);
            if(minColumn<0 || minColumn>17) return 2;
            argc-=2;
        } else break;
    }
    if(argc!=3 && argc!=4) return 2;
    edgeTarget=argc==4 ? stoi(argv[3]) : 199;
    target=stoi(argv[1]); fixedDegree=stoi(argv[2]);
    if((target<=previous || target>maxLoad) ||
       (fixedDegree && (fixedDegree<7 || fixedDegree>width))) return 2;
    int index[limit]{},k=0;
    for(U x=0;x<limit;x++) if(popcount(x)==3) index[x]=k++;
    for(U x=0;x<limit;x++) {
        degreeSet[popcount(x)].set(x);
        for(U f=x;f;f=(f-1)&x) {
            if(popcount(f)==4) {fours[x].push_back(f);covers[f].set(x);}
            if(popcount(f)==3) triples[x].set(index[f]);
        }
        for(U t=0;t<limit;t++) if(!(x&t&~(x<<1))) ordered[t].set(x);
    }
    bool found=visit(0,target,width,limit-2,Masks{}.set());
    if(found) for(auto m:row) cout<<m<<" ";
    auto& report=listCores?cerr:cout;
    if(listCores) report<<packed<<" packing survivors | ";
    report<<target<<" first "<<fixedDegree<<(listCores?" enumerated":found?" possible":" excluded")<<" supports "<<live<<" |";
    for(auto v:nodes) report<<" "<<v;
    report<<endl;
}
