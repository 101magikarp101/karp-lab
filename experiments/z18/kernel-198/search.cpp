// all cores K@>=WT: canonical tree on the large rows (and on size-6 rows while the search below is large),
// then rows of size 6 with capped groups, then smaller rows. Counts nodes of each kind.
// usage: grp K WT STEP ; env TH PM(max pool) LIM(node limit before a prefix is expanded) OUT NOG(no groups) TL(seconds)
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
static int ev(const char*n,int d){return getenv(n)?atoi(getenv(n)):d;}
const int NB=512;typedef bitset<NB> W;static vector<V> pool(7);static V f4;static bool NOG=ev("NOG",0);static int PM=ev("PM",NB);static long LIM=ev("LIM",0),CL=ev("CL",0);static FILE*fo=0;static mutex mx;static atomic<long>HW[200];
struct Run{long n6=0,ns=0,cores=0,cap=0,ng=0,skips=0;V r,rows;V c;int m;vector<vector<W>>M;vector<W>in4;vector<signed char>res;bool over=false;
 bool ok3(u x){for(size_t i=0;i<rows.size();i++)for(size_t j=0;j<i;j++)if(pc(rows[i]&rows[j]&x)>3)return false;return true;}
 void out(){cores++;int w=0;for(u x:rows)w+=pc(x);HW[w]++;if(fo){lock_guard<mutex>l(mx);for(u x:rows)fprintf(fo,"%u ",x);fputc('\n',fo);}}
 void small(const V&cand,int L,int s){ns++;if(!L){out();return;}for(size_t i=0;i<cand.size();i++){u x=cand[i];int cost=6-pc(x);if(cost*L>s)break;V n;for(size_t j=i;j<cand.size();j++){bool g=true;for(u a:rows)if(pc(a&x&cand[j])>3){g=false;break;}if(g&&(j>i||true))n.push_back(cand[j]);}
   rows.push_back(x);V n2;for(u y:n)if(y!=x||ok3(y))n2.push_back(y);small(n2,L-1,s-cost);rows.pop_back();}}
 void go(W S,const vector<W>&C,int L,int s){if(cap&&n6>=cap){over=true;return;}n6++;if(!L){out();return;}
  if(L<=s&&!cap){skips++;V p;for(int z=5;z>=0&&6-z<=s;z--)for(u x:pool[z])if(ok3(x))p.push_back(x);small(p,L,s);}
  int need=L-s;if(need>0){for(;;){W T;for(int v=S._Find_first();v<NB;v=S._Find_next(v))if((int)(S&C[v]).count()>=need-1)T[v]=1;bool e=T==S;S=T;if((int)S.count()<need)return;if(e)break;}}
  W B=S;int room=need-1;if(!NOG)while(room>0&&B.any()){double best=0;int bt=-1,cp=0;for(size_t t=0;t<f4.size();t++)if(res[t]>0){int k=(B&in4[t]).count();if(!k)continue;int q=min<int>(res[t],k);if(q<=room&&(double)k/q>best+1e-9)best=(double)k/q,bt=t,cp=q;}if(bt<0)break;ng++;B&=~in4[bt];room-=cp;}
  for(int v=B._Find_first();v<NB;v=B._Find_next(v)){W T=S&C[v];if(!C[v][v])S[v]=0;T&=S;if((int)T.count()<need-1)continue;vector<W>D(m);for(int z=T._Find_first();z<NB;z=T._Find_next(z))D[z]=C[z]&M[z][v];
   for(size_t t=0;t<f4.size();t++)if((f4[t]&c[v])==f4[t])res[t]--;rows.push_back(c[v]);go(T,D,L-1,s);rows.pop_back();for(size_t t=0;t<f4.size();t++)if((f4[t]&c[v])==f4[t])res[t]++;S[v]=0;}}
 void run(const V&p,int L,int d){r=rows=p;c.clear();u lo=p.size()&&pc(p.back())==6?p.back():0;for(u x:pool[6])if(x>=lo&&ok3(x))c.push_back(x);m=c.size();
  M.assign(m,vector<W>(m));vector<W>C(m);W S;for(int i=0;i<m;i++){S[i]=1;for(int j=0;j<m;j++){bool g=true;for(u a:r)if(pc(a&c[i]&c[j])>3){g=false;break;}if(g)C[i][j]=1;}}
  for(int i=0;i<m;i++)for(int j=0;j<=i;j++){u x=c[i]&c[j];W&t=M[i][j];for(int k=0;k<m;k++)if(pc(x&c[k])<=3)t[k]=1;M[j][i]=t;}
  in4.assign(f4.size(),W());res.assign(f4.size(),2);for(size_t t=0;t<f4.size();t++){for(u x:p)if((x&f4[t])==f4[t])res[t]--;for(int i=0;i<m;i++)if((c[i]&f4[t])==f4[t])in4[t][i]=1;}
  go(S,C,L,d);}};
static vector<V> F;static long hn=0,hr=0,viab=0;static bool fits(const V&r,u x){for(size_t i=0;i<r.size();i++)for(size_t j=0;j<i;j++)if(pc(r[i]&r[j]&x)>3)return false;return true;}
static int psize(const V&r){int m=0;u lo=r.size()&&pc(r.back())==6?r.back():0;for(u x:pool[6])m+=x>=lo&&fits(r,x);return m;}
static vector<string> H;static vector<int> FI;static bool five=false;
// idx: number of the prefix of large rows that is being extended by rows of size 6, or -1
void heavy(const V&r,const V&c,u ties,int need,int k,int idx){A id;for(int i=0;i<12;i++)id[i]=i;bool ex=false;
 if(k<17&&need<=6*k){int m=psize(r);ex=m>PM;if(!ex&&LIM){Run R;R.cap=LIM;R.run(r,k,6*k-need);ex=R.over;}if(!ex&&CL){Run R;R.run(r,k,6*k-need);ex=R.cores>CL;}if(6*k-need>=k){if(ex)five=true;ex=false;}
  if(idx<0){idx=H.size();H.push_back("");}H[idx]+=ex?'1':'0';if(!ex)F.push_back(r),FI.push_back(idx);}
 for(size_t i=0;i<c.size();i++){u x=c[i];int d=pc(x);if(k*d<need)break;if(d<6||(d==6&&!ex))break;if(bad(ties,x))continue;V p=r;p.push_back(x);
  int n2=need-d;V c2;for(size_t j=i;j<c.size();j++){bool g=true;for(u a:r)if(pc(a&x&c[j])>3){g=false;break;}if(g)c2.push_back(c[j]);}
  if(d<=6){int w=0,n=0;for(u y:c2){if(n==k-1)break;if(y==x&&!fits(p,y))continue;w+=pc(y);n++;}if(n<k-1||w<n2){viab++;H[idx]+='3';continue;}}
  Can q{p,false};q.go(0,id,(1u<<(K-1))-1,0);if(q.sm){hr++;if(d==6)H[idx]+='2';continue;}hn++;heavy(p,c2,nt(ties,x),n2,k-1,d==6?idx:-1);}}
int main(int c,char**v){K=atoi(v[1]);WT=atoi(v[2]);STEP=atoi(v[3]);if(getenv("OUT"))fo=fopen(getenv("OUT"),"w");
 V P;for(int s=K;s>=0;s--)for(u x=0;x<(1u<<K);x++)if(pc(x)==s)P.push_back(x);for(int s=0;s<7;s++)for(u x=0;x<(1u<<K);x++)if(pc(x)==s)pool[s].push_back(x);for(u x=0;x<(1u<<K);x++)if(pc(x)==4)f4.push_back(x);
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 heavy({},P,(1u<<(K-1))-1,WT,17,-1);{FILE*f=fopen(getenv("HINT")?getenv("HINT"):"/dev/null","w");size_t t=0;for(auto&h:H)fprintf(f,"%s\n",h.c_str()),t+=h.size();fclose(f);printf("top prefixes %zu, decisions %zu, size-5 conflict %d\n",H.size(),t,five);}printf("K%d W%d tree nodes %ld rejected %ld no room %ld fronts %zu (%.1fs)\n",K,WT,hn,hr,viab,F.size(),el());fflush(stdout);
 mt19937 g(5);vector<V>G=F;if(STEP>1)shuffle(G.begin(),G.end(),g);G.resize(max<size_t>(1,G.size()/STEP));atomic<size_t>q(0),done(0);vector<thread>th;Run T;int TH=ev("TH",8),TL=ev("TL",90);int mp=0;vector<pair<long,V>>top;
 for(int t=0;t<TH;t++)th.emplace_back([&]{for(size_t i;(i=q++)<G.size()&&el()<TL;){V&p=G[i];int w=0;for(u x:p)w+=pc(x);int L=17-p.size(),d=w+6*L-WT;Run R;R.run(p,L,d);lock_guard<mutex>l(mx);done++;T.n6+=R.n6;if(STEP==1){static vector<array<long,3>>S(G.size());S[i]={R.n6,R.cores,R.ns};if(done==G.size()){FILE*f=fopen(getenv("STAT")?getenv("STAT"):"/dev/null","w");for(size_t j=0;j<S.size();j++)fprintf(f,"%d %ld %ld %ld\n",FI[j],S[j][0],S[j][1],S[j][2]);fclose(f);}}T.ns+=R.ns;T.cores+=R.cores;T.ng+=R.ng;T.skips+=R.skips;mp=max(mp,R.m);top.push_back({R.n6,p});}});for(auto&t:th)t.join();
 double f=(double)F.size()/done;printf(" done %zu of %zu, estimates for all: size-6 nodes %.4g groups %.3g, small stages %.3g, small nodes %.4g, cores %.4g, largest pool %d (%.1fs)\n",done.load(),F.size(),T.n6*f,T.ng*f,T.skips*f,T.ns*f,T.cores*f,mp,el());
 printf(" weights:");for(int i=0;i<200;i++)if(HW[i])printf(" %d:%ld",i,HW[i].load());sort(top.rbegin(),top.rend());printf("\n largest:");for(size_t i=0;i<5&&i<top.size();i++){printf(" %ld:",top[i].first);for(u x:top[i].second)printf("%u,",x);}puts("");}
