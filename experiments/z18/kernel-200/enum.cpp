// exact-ish census of cores k@w (17 rows on k cols, no 3 rows sharing 4 cols): heavy part (rows>=7) up to iso by invariant hash, then DFS for 6-,5-,.. rows
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;typedef unsigned u;typedef unsigned long long U;
#define pc __builtin_popcount
int K,WT;static const int TH=getenv("TH")?atoi(getenv("TH")):3;
static U mix(U x){x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;return x^x>>32;}
U inv(const vector<u>&r){int m=r.size();vector<U>R(m),C(K,1);for(int i=0;i<m;i++)R[i]=mix(pc(r[i]));for(int it=0;it<4;it++){vector<U>R2(m),C2(K);for(int i=0;i<m;i++){U s=0;for(int c=0;c<K;c++)if(r[i]>>c&1)s+=mix(C[c]);for(int j=0;j<m;j++)if(j!=i)s+=mix(R[j]*31+pc(r[i]&r[j]));R2[i]=mix(s+R[i]*7);}
 for(int c=0;c<K;c++){U s=0;for(int i=0;i<m;i++)if(r[i]>>c&1)s+=mix(R[i]^77);for(int d=0;d<K;d++)if(d!=c){int k=0;U z=0;for(int i=0;i<m;i++)if((r[i]>>c&1)&&(r[i]>>d&1))k++,z+=mix(R[i]);s+=mix(C[d]*13+k+z);}C2[c]=mix(s+C[c]*5);}R=R2;C=C2;}
 U s=0;for(U x:R)s+=mix(x);for(U x:C)s+=mix(x^3);return s;}
bool ok(const vector<u>&r,u x){for(size_t i=0;i<r.size();i++)for(size_t j=0;j<i;j++)if(pc(x&r[i]&r[j])>3)return false;return true;}
struct Res{double nodes=0,sol=0;};
void dfs(vector<u>&r,vector<u>&c,size_t st,int left,int def,Res&o){ // left rows each size<=6, total deficit exactly def; c sorted by size desc
 for(size_t i=st;i<c.size();i++){int d=6-pc(c[i]);if(d>def)break; if((long)left*d>def)break; // later rows have deficit>=d
  o.nodes++; if(left==1){if(d==def)o.sol++;continue;}
  vector<u>n;n.reserve(c.size()-i);for(size_t j=i;j<c.size();j++){bool g=true;for(u a:r)if(pc(a&c[i]&c[j])>3){g=false;break;}if(g)n.push_back(c[j]);}
  r.push_back(c[i]);dfs(r,n,0,left-1,def-d,o);r.pop_back();}}
int main(int ac,char**v){K=atoi(v[1]);WT=atoi(v[2]);int step=ac>3?atoi(v[3]):1;int ex=WT-17*6;vector<u>P;for(int s=K;s>=7;s--)for(u x=0;x<(1u<<K);x++)if(pc(x)==s)P.push_back(x);vector<u>Q;for(int s=6;s>=2;s--)for(u x=0;x<(1u<<K);x++)if(pc(x)==s)Q.push_back(x);
 vector<vector<u>>L={{}};double TN=0,TS=0;for(int h=0;h<=17;h++){map<string,vector<vector<u>>>G;for(auto&r:L){int e=0;string s;for(u x:r)e+=pc(x)-6,s+=char('0'+pc(x));if(e>=ex)G[s].push_back(r);}
  for(auto&[s,g]:G){int e=0;for(char c:s)e+=c-'0'-6;int left=17-h,def=e-ex;atomic<size_t>q(0);mutex m;Res T;size_t cnt=0;vector<thread>th;for(int t=0;t<TH;t++)th.emplace_back([&]{Res o;size_t n=0;for(size_t i;(i=q++)*step<g.size();){n++;auto r=g[i*step];if(!left){o.sol+=def==0;continue;}vector<u>c;for(u x:Q)if(ok(r,x))c.push_back(x);dfs(r,c,0,left,def,o);}lock_guard<mutex>l(m);T.nodes+=o.nodes;T.sol+=o.sol;cnt+=n;});for(auto&x:th)x.join();
   double f=cnt?(double)g.size()/cnt:0;printf("%-18s classes %7zu left %d def %d nodes %.3g sols %.3g\n",s.c_str(),g.size(),left,def,T.nodes*f,T.sol*f);fflush(stdout);TN+=T.nodes*f;TS+=T.sol*f;}
  // extend by a row no larger than the last; keep only if final excess reachable with bounded deficit
  unordered_map<U,vector<u>>M;for(auto&r:L)for(u x:P){if(!r.empty()&&pc(x)>pc(r.back()))continue;if(!ok(r,x))continue;auto q=r;q.push_back(x);M.emplace(inv(q),q);}L.clear();for(auto&[a,q]:M)L.push_back(q);if(L.empty())break;fprintf(stderr,"h=%d classes %zu\n",h+1,L.size());if(ac>4&&L.size()>(size_t)atof(v[4]))break;}
 printf("TOTAL nodes %.4g sols %.4g\n",TN,TS);}
