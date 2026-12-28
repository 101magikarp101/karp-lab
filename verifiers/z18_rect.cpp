// Independent search. A four-column set may occur at most twice.
// Columns with identical histories form a class. Branch on the number
// of selected columns in each class, splitting it into two children.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
int M,B,target;
vector<int> fours[4096];
int used[4096],deg[18],mask[18];
long long visits[19];
using Parts=vector<int>;

bool lift;
int minimum;
long long extensions;
bool complete(int i,int need) {
    if(!need) {
        if(minimum && i && deg[i-1]==6) return false;
        extensions++;
        return true;
    }
    if(i<need) return false;
    --i;
    // All triples of old columns within selected rows gain a fourth column.
    int m=mask[i]+2048;
    bool ok=true;
    for(int f:fours[m]) if((f&2048) && used[f]==2) {ok=false;break;}
    if(ok) {
        for(int f:fours[m]) if(f&2048) used[f]++;
        mask[i]=m;
        if(complete(i,need-1)) return true;
        mask[i]-=2048;
        for(int f:fours[m]) if(f&2048) used[f]--;
    }
    return (!minimum || deg[i]>6) && complete(i,need);
}

bool square;
long long tested,survive;
vector<U> candidates;
// Count old triples while assigning a new column from top to bottom.
bool selectRows(int i,int need,U set) {
    if(!need) {
        candidates.push_back(set);
        for(;i<M;i++) {
            bool ok=true;
            for(int f:fours[mask[i]|2048])
                if((f&2048) && used[f]==3) { ok=false; break; }
            if(ok) return true;
        }
        return false;
    }
    if(M-i<need) return false;
    auto& list=fours[mask[i]|2048];
    bool ok=true;
    for(int f:list) if((f&2048) && used[f]==3) { ok=false; break; }
    if(ok) {
        for(int f:list) if(f&2048) used[f]++;
        bool done=selectRows(i+1,need-1,set|(1u<<i));
        for(int f:list) if(f&2048) used[f]--;
        if(done) return true;
    }
    return selectRows(i+1,need,set);
}
bool compatible(U rows) {
    for(U a=rows;a;a&=a-1)
    for(U b=a&(a-1);b;b&=b-1)
    for(U c=b&(b-1);c;c&=c-1)
    for(U d=c&(c-1);d;d&=d-1)
        if(popcount(unsigned(mask[countr_zero(a)]&mask[countr_zero(b)]&
                             mask[countr_zero(c)]&mask[countr_zero(d)]))>=2) return false;
    return true;
}
bool pack(int start,int left,vector<U>& chosen) {
    if(!left) return true;
    for(int i=start;i+left<=int(candidates.size());i++) {
        bool ok=true;
        for(U x:chosen) if(!compatible(x&candidates[i])) { ok=false; break; }
        if(!ok) continue;
        chosen.push_back(candidates[i]);
        if(pack(i,left-1,chosen)) return true;
        chosen.pop_back();
    }
    return false;
}

bool search(int i,int left,const Parts& parts) {
    visits[i]++;
    if(minimum) {
        // Every old column must also reach the minimum.
        int excess=0;
        for(int j=0;j<B;j++) {
            int count=0;
            for(int k=0;k<i;k++) count+=(mask[k]>>j)&1;
            if(count+M-i<minimum) return false;
            excess+=max(0,count-minimum);
        }
        if(excess>target-B*minimum) return false;
    }
    if(i==M && square) {
        tested++;
        candidates.clear();
        vector<U> chosen;
        if(selectRows(0,11,0) || pack(0,B==11?4:5,chosen)) survive++;
        return false;
    }
    if(i==M) return left==0 && (!lift || complete(M,minimum ? minimum : 9));
    auto split=[&](auto&& self,int j,int offset,int need,U m,Parts& next)->bool {
        if(need<0 || need>B-offset) return false;
        if(j<int(parts.size())) {
            int size=parts[j];
            for(int x=max(0,need-(B-offset-size));x<=min(size,need);x++) {
                if(x) next.push_back(x);
                if(x<size) next.push_back(size-x);
                if(self(self,j+1,offset+size,need-x,m|(((1u<<x)-1)<<offset),next)) return true;
                if(x<size) next.pop_back();
                if(x) next.pop_back();
            }
            return false;
        }
        // Order remaining rows greedily by degree, then lexicographically
        // by intersection sizes with the previously fixed rows.
        if(i && deg[i]==deg[i-1]) for(int r=0;r<i-1;r++) {
            int diff=popcount(m&mask[r])-popcount(unsigned(mask[i-1]&mask[r]));
            if(diff>0) return false;
            if(diff<0) break;
        }
        for(int f:fours[m]) if(used[f]==2) return false;
        for(int f:fours[m]) used[f]++;
        mask[i]=m;
        bool found=search(i+1,left-deg[i],next);
        for(int f:fours[m]) used[f]--;
        return found;
    };
    Parts next;
    for(int d=min(i?deg[i-1]:B,left);d*(M-i)>=left;d--) {
        if(lift && (d<6 || left-d<6*(M-i-1))) continue;
        deg[i]=d;
        if(split(split,0,0,d,0,next)) return true;
    }
    return false;
}
int main(int argc,char** argv) {
    lift=argc==2 && string(argv[1])=="lift";
    if(argc==3 && string(argv[1])=="restore") {
        minimum=stoi(argv[2]);
        if(minimum!=9 && minimum!=10) return 2;
        lift=true;
    }
    square=argc==3 && string(argv[1])=="square";
    if(square) {
        B=stoi(argv[2]);
        if(B!=10 && B!=11) return 2;
        M=17; target=B==11?112:105;
        lift=B==11;
    }
    if(!square && !lift && argc!=4) return 2;
    if(!square) { M=lift?16:stoi(argv[1]); B=lift?11:stoi(argv[2]); target=lift?106:stoi(argv[3]); }
    if(minimum) { M=17; target=121-minimum; }
    assert(M>0 && M<=17 && B>0 && B<=11 && target>0 && target<=M*B);
    for(unsigned i=0;i<4096;i++)
        for(U f=i;f;f=(f-1)&i) if(popcount(f)==4) fours[i].push_back(f);
    bool found=search(0,target,{B});
    if(square) { cout<<tested<<" cores, "<<survive<<" possible"<<endl; return 0; }
    if(found) for(int i=0;i<M;i++) cout<<mask[i]<<" ";
    cout<<(found?"found":"excluded")<<" |";
    for(int i=0;i<=M;i++) cout<<" "<<visits[i];
    cout<<" extensions "<<extensions<<endl;
}
