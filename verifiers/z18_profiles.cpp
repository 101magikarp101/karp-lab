// Independent degree multiplicity enumeration for a hypothetical 200.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;
using Profile=array<int,19>;
constexpr int cap[]={0,17,34,51,53,61,71,81,90,96,105,112,121,131,141,151,161,171,181};
vector<Profile> sides;
void visit(Profile& p,int d,int n,int w,int slack) {
    if(w<0 || w>d*n || slack<0) return;
    if(!d) {
        if(!n) sides.push_back(p); // degree zero costs 145
        return;
    }
    for(int k=0;k<=n;k++) {
        p[d]=k;
        visit(p,d-1,n-k,w-k*d,slack-k*(d*d-14*d+145-cap[d]));
    }
}
int lower(const Profile& a,const Profile& b) {
    int loads=0,top=0,left=10,odd=0;
    for(int d=18;d;d--) {
        loads+=a[d]*cap[d];
        int take=min(left,b[d]);
        top+=take*d;
        left-=take;
        if(d%2) odd+=b[d];
    }
    loads-=a[11];
    if(top<115 || !odd) loads-=a[10];
    if(!b[12] || b[11]<11) loads-=a[12]+a[13];
    else if(b[11]<14) loads-=max(0,a[12]+a[13]-3);
    int actual=0;
    for(int d=1;d<=18;d++) actual+=b[d]*d*(d-1);
    return actual-loads;
}
int main() {
    Profile p{};
    visit(p,18,18,200,20);
    int best=10000;
    for(auto& a:sides) for(auto& b:sides)
        best=min(best,lower(a,b)+lower(b,a));
    cout<<sides.size()<<" profiles, minimum load excess "<<best<<endl;
    return sides.size()!=1007 || best!=2;
}
