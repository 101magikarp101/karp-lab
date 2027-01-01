// 17 rows on K cols, no 3 rows share 4: search for weight>=W with orbit branching until the group is trivial
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;typedef unsigned u;typedef vector<u> V;
#define pc __builtin_popcount
int K,WT,ex,MAXG;static const int TH=getenv("TH")?atoi(getenv("TH")):3;
bool ok(const V&r,u x){for(size_t i=0;i<r.size();i++)for(size_t j=0;j<i;j++)if(pc(x&r[i]&r[j])>3)return false;return true;}
struct Task{V r,c;int left;};
atomic<long long>nodes(0),sols(0),symn(0);vector<Task>Q;
typedef array<unsigned char,12> Pm;
u app(const Pm&p,u x){u y=0;while(x){int i=__builtin_ctz(x);x&=x-1;y|=1u<<p[i];}return y;}
void autos(const V&r,const V&c,vector<Pm>&G){ // column perms preserving multiset r and set c
 multiset<u>R(r.begin(),r.end());vector<char>inC(1u<<K);for(u x:c)inC[x]=1;
 vector<vector<int>>sg(K);for(int i=0;i<K;i++){map<int,int>m;for(u x:r)if(x>>i&1)m[pc(x)]++;int cc=0;for(u x:c)cc+=x>>i&1;sg[i]={cc};for(auto&[a,b]:m)sg[i].push_back(a*100+b);}
 Pm p;function<void(int,u)>f=[&](int i,u used){if(i==K){V q;for(u x:r)q.push_back(app(p,x));multiset<u>S(q.begin(),q.end());if(S!=R)return;for(u x:c)if(!inC[app(p,x)])return;G.push_back(p);return;}
  for(int j=0;j<K;j++)if(!(used>>j&1)&&sg[i]==sg[j]){p[i]=j;// partial check: row restricted counts as multiset
    map<u,int>a;for(u x:r){u y=0;for(int t=0;t<=i;t++)if(x>>t&1)y|=1u<<p[t];a[y]++;}u um=used|1u<<j;for(u x:r)a[x&um]--;bool g=true;for(auto&[x,n]:a)if(n){g=false;break;}if(g)f(i+1,um);}};f(0,0);}
void dfs(V&r,const V&c,int left){for(size_t i=0;i<c.size();i++){if(0)break;nodes++;if(left==1){sols++;continue;}V n;n.reserve(c.size()-i);for(size_t j=i;j<c.size();j++){bool g=true;for(u a:r)if(pc(a&c[i]&c[j])>3){g=false;break;}if(g)n.push_back(c[j]);}r.push_back(c[i]);dfs(r,n,left-1);r.pop_back();}}
void sym(V r,V c,int left){ if(!left){sols++;return;} if(c.empty())return; symn++;vector<Pm>G;if((int)r.size()<=MAXG)autos(r,c,G);if(G.size()<=1){Q.push_back({r,c,left});return;}
 set<u>C(c.begin(),c.end());vector<V>O;while(!C.empty()){set<u>o;u x=*C.begin();for(auto&g:G)o.insert(app(g,x));for(u y:o)C.erase(y);O.emplace_back(o.begin(),o.end());}
 // largest orbits first
 sort(O.begin(),O.end(),[](const V&a,const V&b){return a.size()>b.size();});set<u>P(c.begin(),c.end());
 for(auto&o:O){V r2=r;r2.push_back(o[0]);V n;for(u y:P){if(ok(r2,y))n.push_back(y);}sym(r2,n,left-1);for(u y:o)P.erase(y);}}
int main(int ac,char**v){K=atoi(v[1]);WT=atoi(v[2]);MAXG=atoi(v[3]);ex=WT-102;
 // heavy classes exactly excess ex made of 7s and 8s.. (deficit 0 only), listed by naive canonical form
 V P;for(int s=K;s>=7;s--)for(u x=0;x<(1u<<K);x++)if(pc(x)==s)P.push_back(x);V S6;for(u x=0;x<(1u<<K);x++)if(pc(x)==6)S6.push_back(x);
 extern unsigned long long inv(const V&);vector<V>L={{}};for(int h=0;h<17&&!L.empty();h++){for(auto&r:L){int e=0;string s;for(u x:r)e+=pc(x)-6,s+=char('0'+pc(x));if(e!=ex)continue;V c;for(u x:S6)if(ok(r,x))c.push_back(x);size_t q0=Q.size();long long n0=symn;sym(r,c,17-h);printf("%s cand %zu symnodes %lld tasks %zu\n",s.c_str(),c.size(),(long long)symn-n0,Q.size()-q0);}
  map<unsigned long long,V>M;for(auto&r:L){int e=0;for(u x:r)e+=pc(x)-6;for(u x:P){if(!r.empty()&&pc(x)>pc(r.back()))continue;if(e+pc(x)-6>ex||!ok(r,x))continue;V q=r;q.push_back(x);M.emplace(inv(q),q);}}L.clear();for(auto&[a,q]:M)L.push_back(q);}
 fflush(stdout);int step=ac>4?atoi(v[4]):1;atomic<size_t>q(0);vector<thread>th;mt19937 g(1);shuffle(Q.begin(),Q.end(),g);size_t lim=Q.size()/step;for(int t=0;t<TH;t++)th.emplace_back([&]{for(size_t i;(i=q++)<lim;){auto r=Q[i].r;dfs(r,Q[i].c,Q[i].left);}});for(auto&x:th)x.join();
 printf("TOTAL symnodes %lld tasks %zu dfs nodes %.4g sols %.4g\n",(long long)symn,Q.size(),(double)nodes*Q.size()/max<size_t>(lim,1),(double)sols*Q.size()/max<size_t>(lim,1));}
typedef unsigned long long U;static U mix(U x){x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;return x^x>>32;}
U inv(const V&r){int m=r.size();vector<U>R(m),C(K,1);for(int i=0;i<m;i++)R[i]=mix(pc(r[i]));for(int it=0;it<4;it++){vector<U>R2(m),C2(K);for(int i=0;i<m;i++){U s=0;for(int c=0;c<K;c++)if(r[i]>>c&1)s+=mix(C[c]);for(int j=0;j<m;j++)if(j!=i)s+=mix(R[j]*31+pc(r[i]&r[j]));R2[i]=mix(s+R[i]*7);}
 for(int c=0;c<K;c++){U s=0;for(int i=0;i<m;i++)if(r[i]>>c&1)s+=mix(R[i]^77);for(int d=0;d<K;d++)if(d!=c){int k=0;U z=0;for(int i=0;i<m;i++)if((r[i]>>c&1)&&(r[i]>>d&1))k++,z+=mix(R[i]);s+=mix(C[d]*13+k+z);}C2[c]=mix(s+C[c]*5);}R=R2;C=C2;}U s=0;for(U x:R)s+=mix(x);for(U x:C)s+=mix(x^3);return s;}
