// Exclude the three remaining 13 x 11 profiles. No load pruning.
#include <bit>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
long long nodes[14];
U row[13];
vector<U> masks[12];
int degree[13];

void visit(int n,U ties) {
    nodes[n]++;
    if(n==13) {
        for(auto r:row) cerr<<r<<" ";
        cerr<<endl;
        exit(1);
    }
    for(U m:masks[degree[n]]) {
        if(ties&m&~(m<<1)) continue;
        if(degree[n]==degree[n-1] && m<row[n-1]) continue;
        bool ok=true;
        for(int i=1;i<n && ok;i++) {
            U p=row[i]&m;
            if(popcount(p)>=4)
                for(int j=0;j<i;j++) if(popcount(p&row[j])>=4) {ok=false;break;}
        }
        if(!ok) continue;
        row[n]=m;
        visit(n+1,ties&~(m^(m<<1)));
    }
}

int main() {
    for(U i=0;i<2048;i++) masks[popcount(i)].push_back(i);
    for(int a:{3,1,0}) {
        for(int i=0;i<13;i++) degree[i]=7+(i<a)-(i>=12-a);
        row[0]=(1u<<degree[0])-1;
        visit(1,2046&~(1u<<degree[0]));
        cout<<a<<" |";
        for(auto& v:nodes) {cout<<" "<<v;v=0;}
        cout<<endl;
    }
}
