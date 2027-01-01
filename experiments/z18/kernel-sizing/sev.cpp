// classes of k sevens on 11 points, 3-wise intersections <=3 (repeats allowed if valid), by invariant hash; then #compatible sixes
#include <bits/stdc++.h>
using namespace std;typedef unsigned u;typedef unsigned long long U;
static U mix(U x){x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;return x^x>>32;}
U inv(const vector<u>&r){int m=r.size();vector<U>R(m,1),C(11,1);for(int it=0;it<4;it++){vector<U>R2(m),C2(11);for(int i=0;i<m;i++){U s=0;for(int c=0;c<11;c++)if(r[i]>>c&1)s+=mix(C[c]);for(int j=0;j<m;j++)if(j!=i)s+=mix(R[j]*31+__builtin_popcount(r[i]&r[j]));R2[i]=mix(s+R[i]*7);}
  for(int c=0;c<11;c++){U s=0;for(int i=0;i<m;i++)if(r[i]>>c&1)s+=mix(R[i]^77);for(int d=0;d<11;d++)if(d!=c){int k=0;U z=0;for(int i=0;i<m;i++)if((r[i]>>c&1)&&(r[i]>>d&1))k++,z+=mix(R[i]);s+=mix(C[d]*13+k+z);}C2[c]=mix(s+C[c]*5);}R=R2;C=C2;}
 U s=0;for(U x:R)s+=mix(x);for(U x:C)s+=mix(x^3);return s;}
int main(){vector<u>P;for(u x=0;x<2048;x++)if(__builtin_popcount(x)==7)P.push_back(x);vector<vector<u>>L={{P[0]}};
 for(int k=2;k<=8;k++){unordered_map<U,vector<u>>M;long raw=0;for(auto&r:L)for(u x:P){bool ok=true;for(size_t i=0;ok&&i<r.size();i++)for(size_t j=0;j<i;j++)if(__builtin_popcount(x&r[i]&r[j])>3){ok=false;break;}if(!ok)continue;raw++;auto q=r;q.push_back(x);M.emplace(inv(q),q);}L.clear();for(auto&[h,q]:M)L.push_back(q);printf("k=%d classes %zu raw %ld\n",k,L.size(),raw);fflush(stdout);if(L.size()>300000)break;}
 map<int,int>V;double tot=0;for(auto&r:L){int v=0;for(u x=0;x<2048;x++)if(__builtin_popcount(x)==6){bool ok=true;for(size_t i=0;ok&&i<r.size();i++)for(size_t j=0;j<i;j++)if(__builtin_popcount(x&r[i]&r[j])>3){ok=false;break;}v+=ok;}V[v/20*20]++;tot+=v;}
 printf("avg sixes %.1f:",tot/L.size());for(auto&[a,b]:V)printf(" %d:%d",a,b);puts("");ofstream o("sev8.txt");for(auto&r:L){for(u x:r)o<<x<<' ';o<<'\n';}}
