// Pilot only. Test weight 121 with specified minimum column degree.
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

int add;
bool extend() {
    // Restore a minimum column. Six-rows must all receive a one.
    U forced=0;
    for(int i=0;i<height;i++) if(popcount(row[i])==6) forced|=1u<<i;
    for(U b=131071^forced;;b=(b-1)&~forced) {
        U x=b|forced;
        if(popcount(x)!=add) {if(!b) break; continue;}
        bool legal=true;
        for(U a=x;a&&legal;a&=a-1)
        for(U b=a&(a-1);b&&legal;b&=b-1)
        for(U c=b&(b-1);c;c&=c-1) {
            U common=row[countr_zero(a)]&row[countr_zero(b)]&row[countr_zero(c)];
            if(popcount(common)>=3) {legal=false;break;}
        }
        if(legal) {
            for(int i=0;i<height;i++) row[i]|=((x>>i)&1)<<11;
            return true;
        }
        if(!b) break;
    }
    return false;
}

bool visit(int n,U ties,int left,int high) {
    nodes[n]++;
    if(n>=6) {
        int deficit=0;
        for(int j=0;j<11;j++) {
            int count=0;
            for(int i=0;i<n;i++) count+=row[i]>>j&1;
            if(count+height-n<add) return false;
            deficit+=max(0,add-count);
        }
        if(deficit>left) return false;
    }
    if(n==height) return left==0 && extend();
    for(int d=min(left,high);d*(height-n)>=left;--d)
    for(U m:masks[d]) {
        if(d<6 || left-d<6*(height-n-1)) break;
        if(ties&m&~(m<<1)) continue;
        if(n && d==high && m<row[n-1]) continue;
        bool ok=true;
        for(int i=1;i<n && ok;i++) {
            U p=row[i]&m;
            if(popcount(p)>=3)
                for(int j=0;j<i;j++) if(popcount(p&row[j])>=4 || (d==6 && popcount(row[j])==6 && popcount(p&row[j])>=3)) {ok=false;break;}
        }
        if(!ok) continue;
        row[n]=m;
        if(visit(n+1,ties&~(m^(m<<1)),left-d,d)) return true;
    }
    return false;
}

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    add=stoi(argv[1]);
    if(add!=9 && add!=10) return 2;
    height=17;
    width=11;
    int target=121-add;
    for(U i=0;i<(1u<<width);i++) masks[popcount(i)].push_back(i);
    bool found=visit(0,(1u<<width)-2,target,width);
    if(found) for(int i=0;i<height;i++) cout<<row[i]<<" ";
    cout<<(found?"found":"excluded")<<" |";
    for(int i=0;i<=height;i++) cout<<" "<<nodes[i];
    cout<<endl;
}
