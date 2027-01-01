// double-lex search with full lex-min canonicity test on prefixes up to depth CD; counts nodes, rejects and witness depth
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;typedef unsigned u;typedef vector<u> V;
#define pc __builtin_popcount
int K,WT,CD,CS;static const int TH=getenv("TH")?atoi(getenv("TH")):3;
struct S{V r;V c;u ties;int need;};
static inline bool bad(u ties,u x){return ties&~x&(x>>1);}
static inline u nt(u ties,u x){return ties&~(x^(x>>1));}
// columns: cur[pos]=original column at pos, with block ends in ties
struct Can{const V&p;int dep;bool smaller;int wd;
 void go(int i,const array<signed char,12>&pos,u ties,u used){ if(smaller||i==(int)p.size())return;
  for(int r=0;r<(int)p.size()&&!smaller;r++){if(used>>r&1)continue;if(pc(p[r])<pc(p[i]))break;if(pc(p[r])>pc(p[i])){smaller=true;wd=i+1;return;}
   array<signed char,12>q;u m=0,t2=0;int a=0;while(a<K){int b=a;while(b<K-1&&(ties>>b&1))b++;int w=a;for(int z=a;z<=b;z++)if(p[r]>>pos[z]&1)q[w++]=pos[z],m|=1u<<(w-1);int o=w;for(int z=a;z<=b;z++)if(!(p[r]>>pos[z]&1))q[w++]=pos[z];for(int z=a;z<b;z++)if(z+1!=o)t2|=1u<<z;a=b+1;}
   if(m<p[i]){smaller=true;wd=i+1;return;}if(m==p[i])go(i+1,q,t2,used|1u<<r);}}
 };
bool canon(const V&p,int&wd){Can c{p,0,false,0};array<signed char,12>id;for(int i=0;i<12;i++)id[i]=i;c.go(0,id,(1u<<(K-1))-1,0);wd=c.wd;return !c.smaller;}

#include <bitset>
static vector<u> Six;static vector<vector<int>> dummy;
static mutex lm;static map<int,int> HU[2];static long ga[4][8];static long tot12=0;static FILE*fo=0;
static void leaf(const V&r){ static thread_local mt19937 g(5);static int keep=getenv("KEEP")?atoi(getenv("KEEP")):1;if(g()%keep)return;
 vector<u>Z,F;for(int a=0;a<17;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)for(int d=0;d<c;d++){int z=pc(r[a]&r[b]&r[c]&r[d]);u q=1u<<a|1u<<b|1u<<c|1u<<d;if(z==3)Z.push_back(q);else if(z==2)F.push_back(q);}
 vector<u>U;bool big=false;for(u x:Six){bool o=true;for(u q:Z)if(!(q&x)){o=false;break;}if(o)U.push_back(x);}
 // size>=12 allowed? a 5-subset hitting all
 set<u>five;for(u x:U){for(u y=x;y;y&=y-1){u z=x&~(y&-y);bool o=true;for(u q:Z)if(!(q&z)){o=false;break;}if(o)big=true;}}
 int res[3];for(int mode=0;mode<3;mode++){vector<u>L=U;int n=0;while(!L.empty()&&n<20){u T=L[0];u best=0;int bk=-1;for(u q:F)if(!(q&T)){int k=0;if(mode==0){best=q;break;}if(mode==2){best=q;}else{for(u x:L)k+=!(x&q);if(k>bk)bk=k,best=q;}}if(!best){n=99;break;}vector<u>N;for(u x:L)if(x&best)N.push_back(x);L=N;n++;}res[mode]=n;}
 lock_guard<mutex>l(lm);HU[big][min<int>(U.size(),40)]++;for(int m=0;m<3;m++)ga[m][min(res[m],7)]++;if(fo){for(u x:r)fprintf(fo,"%u ",x);fputc('\n',fo);}}
struct Cnt{double n[18]={},rej[18]={},sol=0,w[18]={};};
void dfs(const S&s,int k,Cnt&o,int stop,vector<S>*out){if(!k){o.sol++;leaf(s.r);return;}if((int)s.r.size()==stop){out->push_back(s);return;}
 for(size_t i=0;i<s.c.size();i++){u x=s.c[i];int d=pc(x);if(k*d<s.need)break;if(bad(s.ties,x))continue;S n;n.r=s.r;n.r.push_back(x);int h=n.r.size();
  if(h<=CD&&d>=CS){int wd;if(!canon(n.r,wd)){o.rej[h]++;o.w[wd]++;continue;}}
  o.n[h]++;n.ties=nt(s.ties,x);n.need=max(0,s.need-d);for(size_t j=i;j<s.c.size();j++){bool g=true;for(u a:s.r)if(pc(a&x&s.c[j])>3){g=false;break;}if(g)n.c.push_back(s.c[j]);}
  if(k>1&&n.c.empty())continue;dfs(n,k-1,o,stop,out);}}
int main(int ac,char**v){for(u x=0;x<(1u<<17);x++)if(pc(x)==6)Six.push_back(x);if(getenv("OUT"))fo=fopen(getenv("OUT"),"w");K=atoi(v[1]);WT=atoi(v[2]);CD=atoi(v[3]);CS=atoi(v[4]);size_t stp=atoi(v[5]);int D=ac>6?atoi(v[6]):5;
 V P;for(int s=K;s>=0;s--)for(u x=0;x<(1u<<K);x++)if(pc(x)==s)P.push_back(x);
 S root{{},P,(1u<<(K-1))-1,WT};vector<S>L;Cnt T;dfs(root,17,T,D,&L);mt19937 g(1);shuffle(L.begin(),L.end(),g);size_t m=max<size_t>(1,L.size()/stp);atomic<size_t>q(0);mutex mx;vector<thread>th;double f=(double)L.size()/m;
 for(int t=0;t<TH;t++)th.emplace_back([&]{Cnt o;for(size_t i;(i=q++)<m;)dfs(L[i],17-D,o,99,0);lock_guard<mutex>l(mx);for(int i=0;i<18;i++)T.n[i]+=o.n[i]*f,T.rej[i]+=o.rej[i]*f,T.w[i]+=o.w[i]*f;T.sol+=o.sol*f;});for(auto&x:th)x.join();
 double a=0,b=0;printf("K%d W%d CD%d CS%d top %zu\n nodes",K,WT,CD,CS,L.size());for(int i=1;i<=17;i++){printf(" %.3g",T.n[i]);a+=T.n[i];}printf("\n rej  ");for(int i=1;i<=17;i++){printf(" %.3g",T.rej[i]);b+=T.rej[i];}printf("\n witdepth");for(int i=1;i<=17;i++)printf(" %.3g",T.w[i]);printf("\n total nodes %.4g rejects %.4g sols %.4g\n",a,b,T.sol); for(int b=0;b<2;b++){printf("|U| (12-sets allowed=%d):",b);for(auto[a,n]:HU[b])printf(" %d:%d",a,n);puts("");}for(int m=0;m<3;m++){printf("rule %d extra quads:",m);for(int i=0;i<8;i++)printf(" %d:%ld",i,ga[m][i]);puts("");}}