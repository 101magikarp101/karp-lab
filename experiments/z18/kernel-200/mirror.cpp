// native mirror of the kernel light search: fronts by canonical tree, then stages by row size. counts per depth.
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;typedef unsigned u;typedef vector<u> V;
#define pc __builtin_popcount
int K,WT,STEP;typedef array<signed char,12> A;
static u nt(u t,u x){return t&~(x^(x>>1));}static bool bad(u t,u x){return t&~x&(x>>1);}
static u place(const A&pos,u ties,u x,A&q,u&t2){u m=0;t2=0;int a=0;while(a<K){int b=a;while(b<K-1&&(ties>>b&1))b++;int w=a;for(int z=a;z<=b;z++)if(x>>pos[z]&1)q[w++]=pos[z],m|=1u<<(w-1);int o=w;for(int z=a;z<=b;z++)if(!(x>>pos[z]&1))q[w++]=pos[z];for(int z=a;z<b;z++)if(z+1!=o)t2|=1u<<z;a=b+1;}return m;}
struct Can{const V&p;bool sm;void go(int i,const A&pos,u ties,u used){if(sm)return;if(i==(int)p.size())return;for(int r=0;r<(int)p.size()&&!sm;r++){if(used>>r&1)continue;if(pc(p[r])<pc(p[i]))break;A q;u t2,m=place(pos,ties,p[r],q,t2);if(m<p[i]){sm=true;return;}if(m==p[i])go(i+1,q,t2,used|1u<<r);}}};
vector<V> F;void heavy(const V&r,const V&c,u ties,int need,int k){A id;for(int i=0;i<12;i++)id[i]=i;
 for(size_t i=0;i<c.size();i++){u x=c[i];int d=pc(x);if(k*d<need)break;if(bad(ties,x))continue;V p=r;p.push_back(x);Can q{p,false};q.go(0,id,(1u<<(K-1))-1,0);if(q.sm)continue;int n2=need-d;if(n2<=6*(k-1))F.push_back(p);V c2;for(size_t j=i;j<c.size();j++){bool g=true;for(u a:r)if(pc(a&x&c[j])>3){g=false;break;}if(g)c2.push_back(c[j]);}heavy(p,c2,nt(ties,x),n2,k-1);}}
typedef array<unsigned long long,194> B;static vector<u> S11;static B NB[17];static B FULL;
static void initB(){for(u x=0;x<(1u<<17);x++)if(pc(x)==11)S11.push_back(x);for(auto&b:NB)b.fill(0);FULL.fill(0);for(size_t i=0;i<S11.size();i++){FULL[i/64]|=1ull<<(i%64);for(int r=0;r<17;r++)if(S11[i]>>r&1)NB[r][i/64]|=1ull<<(i%64);}}
static int cntB(const B&b){int n=0;for(auto w:b)n+=__builtin_popcountll(w);return n;}
static int lowB(const B&b){for(int i=0;i<194;i++)if(b[i])return i*64+__builtin_ctzll(b[i]);return -1;}
static vector<u> P2;
static bool finB(B U,const V&R,int k){int n=R.size();vector<u>W;for(u T:P2){u v=0;for(int r=0;r<n;r++)if((R[r]&T)==T)v|=1u<<r;if(pc(v)>=4)W.push_back(v);}
 while(true){int b=lowB(U);if(b<0)return true;if(k--==0)return false;u I=S11[b];auto first=[&](u J){for(size_t t=0;t<W.size();t++)if(pc(W[t]&J)>=4)return (int)t;return -1;};int g=first(I);if(g<0)return false;B T=U;T[b/64]&=T[b/64]-1;for(int i=0;i<5;i++){int c=lowB(T);if(c<0)break;T[c/64]&=T[c/64]-1;u J=I&S11[c];int h=first(J);if(h>=0)I=J,g=h;}
  u v=W[g]&I;int q[4];for(int i=0;i<4;i++){q[i]=__builtin_ctz(v);v&=v-1;}for(int i=0;i<194;i++)U[i]&=~(NB[q[0]][i]&NB[q[1]][i]&NB[q[2]][i]&NB[q[3]][i]);}}
static int PK=getenv("PK")?atoi(getenv("PK")):-1,FROM=getenv("FROM")?atoi(getenv("FROM")):99;
struct Cnt{double cut[18]={},us[18]={};double it[18]={},dead[18]={},leaf=0,st=0;};
struct Run{B Us[18];void push(int j,u x){B U=Us[j];for(int a=0;a<j;a++)for(int b=0;b<a;b++){u m=r[a]&r[b]&x;if(pc(m)<3)continue;for(int c=0;c<b;c++)if(pc(m&r[c])>=3)for(int i=0;i<194;i++)U[i]&=~(NB[a][i]&NB[b][i]&NB[c][i]&NB[j][i]);}Us[j+1]=U;}V r;Cnt*o;V*pool;// pool[s]
 bool ok(u x,int n){for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(pc(r[i]&r[j]&x)>3)return false;return true;}
 void stage(int s,const V&S,int L,int d){ // rows of size s, L rows left, slack d
  if(L==0){o->leaf++;return;}
  for(int i=(int)S.size()-1;i>=0;i--){u x=S[i];o->it[L]++;V T;int n=r.size();for(int j=0;j<=i;j++){bool g=true;for(u a:r)if(pc(a&x&S[j])>3){g=false;break;}if(g)T.push_back(S[j]);}
   push(n,x);r.push_back(x);o->us[L-1]+=cntB(Us[n+1]);if(PK>=0&&L<=FROM&&finB(Us[n+1],r,PK)){o->cut[L]++;r.pop_back();continue;}if(L>1&&d<L-1&&(int)T.size()==0)o->dead[L]++;stage(s,T,L-1,d);r.pop_back();}
  if(L<=d&&s>0){V T;o->st++;for(u x:pool[s-1])if(ok(x,r.size()))T.push_back(x);stage(s-1,T,L,d-L);}}};
int main(int c,char**v){K=atoi(v[1]);WT=atoi(v[2]);STEP=atoi(v[3]);V P;for(int s=K;s>=7;s--)for(u x=0;x<(1u<<K);x++)if(pc(x)==s)P.push_back(x);heavy({},P,(1u<<(K-1))-1,WT,17);
 initB();for(int a=0;a<K;a++)for(int b=0;b<a;b++)P2.push_back(1u<<a|1u<<b);vector<V>pool(7);for(int s=0;s<7;s++)for(u x=0;x<(1u<<K);x++)if(pc(x)==s)pool[s].push_back(x);
 mt19937 g(5);vector<V>G=F;if(STEP>1){shuffle(G.begin(),G.end(),g);G.resize(max<size_t>(1,G.size()/STEP));}double f=(double)F.size()/G.size();Cnt T;atomic<size_t>q(0);mutex mx;vector<thread>th;vector<double>per(G.size());
 for(int t=0;t<5;t++)th.emplace_back([&]{for(size_t i;(i=q++)<G.size();){Cnt o;V&p=G[i];int w=0;for(u x:p)w+=pc(x);int L=17-p.size(),d=w+6*L-WT;if(d<0)continue;Run R;R.o=&o;R.pool=pool.data();R.Us[0]=FULL;for(size_t z=0;z<p.size();z++){R.push(z,p[z]);R.r.push_back(p[z]);}if(PK>=0&&finB(R.Us[p.size()],R.r,PK))continue;V S;for(u x:pool[6])if(R.ok(x,p.size()))S.push_back(x);R.stage(6,S,L,d);lock_guard<mutex>l(mx);for(int i=0;i<18;i++)T.it[i]+=o.it[i]*f,T.dead[i]+=o.dead[i]*f,per[i]+=0;T.leaf+=o.leaf*f;for(int i=0;i<18;i++)T.cut[i]+=o.cut[i]*f,T.us[i]+=o.us[i]*f;T.st+=o.st*f;double s=0;for(double z:o.it)s+=z;per[i]=s;}});for(auto&t:th)t.join();
 double s=0;for(double z:T.it)s+=z;printf("K%d W%d fronts %zu sampled %zu iterations %.4g leaves %.4g stage drops %.4g\n by rows left:",K,WT,F.size(),G.size(),s,T.leaf,T.st);for(int i=1;i<17;i++)if(T.it[i])printf(" %d:%.3g(%.2g)",i,T.it[i],T.dead[i]);sort(per.rbegin(),per.rend());printf("\n cut:");for(int i=1;i<17;i++)if(T.it[i])printf(" %d:%.3g",i,T.cut[i]);printf("\n mean U after row, by rows left then:");for(int i=0;i<16;i++)if(T.it[i+1])printf(" %d:%.3g",i,T.us[i]/T.it[i+1]);printf("\n largest prefixes:");for(size_t i=0;i<per.size()&&i<8;i++)printf(" %.3g",per[i]);puts("");}
