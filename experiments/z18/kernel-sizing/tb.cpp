// like tcount but prune by pair-overlap budget. args file step budget
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned u;typedef unsigned long long U;typedef unsigned __int128 W;
#define pc __builtin_popcount
static vector<vector<u>>SS;static double BUD;
static const double f5=.476,f8=.312,ir=.68;
struct Ctx{vector<u>V;int n;vector<vector<W>>P;double N[12]={},A[12]={};vector<int>ch;int tau[11][11]={};int sum[11]={};double s0=0;};
static double lb(Ctx&c,int rem){ // min penalty: counts of pairs by current value
 int h[20]={};for(int a=0;a<11;a++)for(int b=0;b<a;b++)h[c.tau[a][b]]++;int X=15*rem;double p=0;
 // forced: values v>6 cost f8*(v-6); deficits below 5 want x
 int need=0,cap=0;for(int v=0;v<20;v++)if(h[v]){if(v>6)p+=f8*(v-6)*h[v];else{int mx=min(v+rem,6);int lo=min(v+rem,5);if(v+rem<5)p+=f5*(5-v-rem)*h[v];need+=max(0,lo-v)*h[v];cap+=(mx-v)*h[v];}}
 if(X<need)p+=f5*(need-X);if(X>cap)p+=f8*(X-cap);
 double q=0;for(int a=0;a<11;a++){int s=c.sum[a];if(rem==0)q+=abs(s-10)*ir/2;else if(s>10)q+=(s-10)*ir/2;else if(s+rem<10)q+=(10-s-rem)*ir/2;}return p+q;}
static void rec(Ctx&c,int k,W cand){while(cand){U lo=(U)cand;int v=lo?__builtin_ctzll(lo):64+__builtin_ctzll((U)(cand>>64));cand&=cand-1;u r=c.V[v];c.N[k+1]++;for(int a=0;a<11;a++)if(r>>a&1){c.sum[a]++;for(int b=0;b<a;b++)if(r>>b&1)c.tau[a][b]++;}
  if(lb(c,8-k)<=BUD){c.A[k+1]++;if(k+1<9){W nc=cand;for(int x:c.ch)nc&=c.P[x][v];nc&=c.P[v][v];c.ch.push_back(v);rec(c,k+1,nc);c.ch.pop_back();}}
  for(int a=0;a<11;a++)if(r>>a&1){c.sum[a]--;for(int b=0;b<a;b++)if(r>>b&1)c.tau[a][b]--;}}}
int main(int ac,char**v){ifstream f(v[1]);int step=atoi(v[2]);BUD=atof(v[3]);string l;int i=0;while(getline(f,l)){stringstream s(l);vector<u>r;u x;while(s>>x)r.push_back(x);if(i++%step==0)SS.push_back(r);}
 vector<Ctx>R(SS.size());atomic<int>q(0);vector<thread>th;for(int t=0;t<9;t++)th.emplace_back([&]{for(int j;(j=q++)<(int)SS.size();){auto&S=SS[j];Ctx&c=R[j];for(u x=0;x<2048;x++)if(pc(x)==6){bool o=true;for(int a=0;a<8&&o;a++)for(int b=0;b<a;b++)if(pc(S[a]&S[b]&x)>3){o=false;break;}if(o)c.V.push_back(x);}
   int n=c.n=c.V.size();c.P.assign(n,vector<W>(n,0));for(int a=0;a<n;a++)for(int b=0;b<n;b++){u y=c.V[a]&c.V[b];bool pb=false;if(a!=b){for(u s:S)if(pc(y&s)>3)pb=true;}for(int d=0;d<n;d++){bool bad=false;if(a==b){if(d!=a)for(u s:S)if(pc(s&c.V[a]&c.V[d])>3)bad=true;}else if(pb||pc(y&c.V[d])>3)bad=true;if(!bad)c.P[a][b]|=(W)1<<d;}}
   for(u s:S)for(int a=0;a<11;a++)if(s>>a&1){c.sum[a]++;for(int b=0;b<a;b++)if(s>>b&1)c.tau[a][b]++;}
   c.s0=lb(c,9);if(c.s0<=BUD)rec(c,0,n==128?~(W)0:(((W)1<<n)-1));}});for(auto&x:th)x.join();
 double T[12]={},A[12]={};int al=0;for(auto&c:R){for(int k=1;k<=9;k++)T[k]+=c.N[k],A[k]+=c.A[k];al+=c.s0<=BUD;}int m=R.size();printf("B=%.2f S=%d alive S %d visited/alive per S:",BUD,m,al);double tv=0;for(int k=1;k<=9;k++)printf(" %.0f/%.0f",T[k]/m,A[k]/m),tv+=T[k]/m;printf(" | total visited %.2e, x8176 = %.2e, leaves x8176 = %.2e\n",tv,tv*8176,A[9]/m*8176);}
