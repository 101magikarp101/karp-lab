// Independent rectangular search by lexicographically minimal row lists.
// Bit 0 is the first column. Ties mark adjacent equal column prefixes.
#include <bit>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
long long nodes[19];
U row[18];
vector<U> masks[19];
int height,width;

bool lift;
int outside;
long long cores,possible;
// A column missing the anchor can select no four rows with three
// common old columns. Try all subsets of the required minimum size.
vector<U> choices;
void support(int n,int need,U selected) {
    if(!need) { choices.push_back(selected); return; }
    for(int i=n-1;i>=need-1;--i) {
        bool ok=true;
        for(U a=selected;a&&ok;a&=a-1)
        for(U b=a&(a-1);b&&ok;b&=b-1) {
            U m=row[i]&row[countr_zero(a)]&row[countr_zero(b)];
            if(popcount(m)<3) continue;
            for(U c=b&(b-1);c;c&=c-1)
                if((row[countr_zero(c)]&m)==m) { ok=false; break; }
        }
        if(ok) support(i,need-1,selected|(1u<<i));
    }
}

U col[11];
bool clique(const vector<U>& pool,int need) {
    if(!need) return true;
    for(int i=need-1;i<int(pool.size());i++) {
        vector<U> next;
        for(int j=0;j<=i;j++) {
            U common=pool[i]&pool[j];
            bool ok=true;
            for(int x=1;x<width && ok;x++)
            for(int y=0;y<x;y++)
                if(popcount(common&col[x]&col[y])>=4) { ok=false; break; }
            if(ok) next.push_back(pool[j]);
        }
        if(clique(next,need-1)) return true;
    }
    return false;
}
bool extend() {
    // Every candidate column is a nine-subset of the core rows.
    for(U x=0;x<65536;x++) if(popcount(x)==9) {
        bool legal=true;
        for(U a=x;a&&legal;a&=a-1)
        for(U b=a&(a-1);b&&legal;b&=b-1)
        for(U c=b&(b-1);c;c&=c-1) {
            U common=row[countr_zero(a)]&row[countr_zero(b)]&row[countr_zero(c)];
            if(popcount(common)>=3) {legal=false;break;}
        }
        if(legal) {
            for(int i=0;i<16;i++) row[i]|=((x>>i)&1)<<11;
            return true;
        }
    }
    return false;
}

bool visit(int n,U ties,int left,int high) {
    nodes[n]++;
    if(n==height && outside) {
        cores++;
        choices.clear();
        support(n,12,0);
        if(!choices.empty()) { possible++; return false; }
        support(n,11,0);
        for(int j=0;j<width;j++) {
            col[j]=0;
            for(int i=0;i<n;i++) col[j]|=((row[i]>>j)&1)<<i;
        }
        possible+=clique(choices,width==11?7:5);
        return false;
    }
    if(n==height) return left==0 && (!lift || extend());
    for(int d=min(left,high);d*(height-n)>=left;--d)
    for(U m:masks[d]) {
        if((lift || (outside && width==11)) && (d<6 || left-d<6*(height-n-1))) break;
        if(ties&m&~(m<<1)) continue;
        if(n && d==high && m<row[n-1]) continue;
        bool ok=true;
        for(int i=1;i<n && ok;i++) {
            U p=row[i]&m;
            if(popcount(p)>=4)
                for(int j=0;j<i;j++) if(popcount(p&row[j])>=4) {ok=false;break;}
        }
        if(!ok) continue;
        row[n]=m;
        if(visit(n+1,ties&~(m^(m<<1)),left-d,d)) return true;
    }
    return false;
}

int main(int argc,char** argv) {
    lift=argc==2 && string(argv[1])=="lift";
    if(argc==5) {
        if(string(argv[4])!="square" || string(argv[1])!="17") return 2;
        outside=1;
        if(!((string(argv[2])=="11" && string(argv[3])=="112") ||
             (string(argv[2])=="10" && string(argv[3])=="105"))) return 2;
    }
    if(!lift && !outside && argc!=4) return 2;
    height=lift?16:stoi(argv[1]);width=lift?11:stoi(argv[2]);int target=lift?106:stoi(argv[3]);
    assert(height>=1 && height<=18 && width>=1 && width<=18 && target>=1 && target<=height*width);
    for(U i=0;i<(1u<<width);i++) masks[popcount(i)].push_back(i);
    bool found=visit(0,(1u<<width)-2,target,width);
    if(outside) { cout<<cores<<" cores, "<<possible<<" possible"<<endl; return 0; }
    if(found) for(int i=0;i<height;i++) cout<<row[i]<<" ";
    cout<<(found?"found":"excluded")<<" |";
    for(int i=0;i<=height;i++) cout<<" "<<nodes[i];
    cout<<endl;
}
