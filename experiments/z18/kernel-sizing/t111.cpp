// per S class: candidates, #k-subsets of compatible 6-rows, k=1..9
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned u;typedef unsigned long long U;typedef unsigned __int128 W;
#define pc __builtin_popcount
static vector<vector<u>>SS;
struct Ctx{vector<u>V;int n;vector<vector<W>>P;double N[12]={};vector<int>ch;};
static void rec(Ctx&c,int k,W cand){while(cand){U lo=(U)cand;int v=lo?__builtin_ctzll(lo):64+__builtin_ctzll((U)(cand>>64));cand&=cand-1;c.N[k+1]++;if(k+1==8)continue;W nc=cand;for(int x:c.ch)nc&=c.P[x][v];nc&=c.P[v][v];c.ch.push_back(v);rec(c,k+1,nc);c.ch.pop_back();}}
int main(int ac,char**v){ifstream f(v[1]);int step=atoi(v[2]);string l;int i=0;while(getline(f,l)){stringstream s(l);vector<u>r;u x;while(s>>x)r.push_back(x);if(i++%step==0)SS.push_back(r);}
 {vector<vector<u>>T;for(auto&S:SS)for(u x=0;x<2048;x++)if(pc(x)==7){bool o=true;for(int a=0;a<8&&o;a++)for(int b=0;b<a;b++)if(pc(S[a]&S[b]&x)>3){o=false;break;}if(o){auto Z=S;Z.push_back(x);T.push_back(Z);}}printf("9th row choices per class %.1f\n",(double)T.size()/SS.size());SS=T;}
 vector<Ctx>R(SS.size());atomic<int>q(0);vector<thread>th;for(int t=0;t<9;t++)th.emplace_back([&]{for(int j;(j=q++)<(int)SS.size();){auto&S=SS[j];Ctx&c=R[j];for(u x=0;x<2048;x++)if(pc(x)==6){bool o=true;for(int a=0;a<(int)S.size()&&o;a++)for(int b=0;b<a;b++)if(pc(S[a]&S[b]&x)>3){o=false;break;}if(o)c.V.push_back(x);}
   int n=c.n=c.V.size();c.P.assign(n,vector<W>(n,0));for(int a=0;a<n;a++)for(int b=0;b<n;b++){u y=c.V[a]&c.V[b];bool pb=false;if(a!=b){for(u s:S)if(pc(y&s)>3)pb=true;}for(int d=0;d<n;d++){bool bad=false;if(a==b){if(d!=a)for(u s:S)if(pc(s&c.V[a]&c.V[d])>3)bad=true;}else if(pb||pc(y&c.V[d])>3)bad=true;if(!bad)c.P[a][b]|=(W)1<<d;}}
   rec(c,0,n==128?~(W)0:(((W)1<<n)-1));}});for(auto&x:th)x.join();
 double T[12]={},mx=0;double nn=0;for(auto&c:R){for(int k=1;k<=9;k++)T[k]+=c.N[k];nn+=c.n;double s=0;for(int k=1;k<9;k++)s+=c.N[k];mx=max(mx,s);}int m=R.size();printf("S=%d cand %.1f avg N_k:",m,nn/m);for(int k=1;k<=9;k++)printf(" %.0f",T[k]/m);printf(" max nodes %.0f\n",mx);}
