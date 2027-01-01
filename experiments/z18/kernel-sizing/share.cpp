// list all cores of one S class; evaluate weight functions on them with T-row relabelling
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned u;typedef unsigned long long U;typedef unsigned __int128 W;
#define pc __builtin_popcount
static vector<u>S,V;static vector<vector<W>>P;static vector<array<unsigned char,9>>sol;static vector<int>ch;
static void rec(int k,W cand){while(cand){U lo=(U)cand;int v=lo?__builtin_ctzll(lo):64+__builtin_ctzll((U)(cand>>64));cand&=cand-1;ch.push_back(v);if(k==8){array<unsigned char,9>a;for(int i=0;i<9;i++)a[i]=ch[i];sol.push_back(a);}else{W nc=cand&P[v][v];for(int i=0;i<k;i++)nc&=P[ch[i]][v];rec(k+1,nc);}ch.pop_back();}}
int main(int c,char**v){ // args: sevfile index mode [lambda file] [restarts]
 ifstream f(v[1]);string l;int idx=atoi(v[2]);for(int i=0;i<=idx;i++)getline(f,l);{stringstream s(l);u x;while(s>>x)S.push_back(x);}
 for(u x=0;x<2048;x++)if(pc(x)==6){bool o=true;for(int a=0;a<8&&o;a++)for(int b=0;b<a;b++)if(pc(S[a]&S[b]&x)>3){o=false;break;}if(o)V.push_back(x);}
 int n=V.size();P.assign(n,vector<W>(n,0));for(int a=0;a<n;a++)for(int b=0;b<n;b++){u y=V[a]&V[b];bool pb=false;if(a!=b)for(u s:S)if(pc(y&s)>3)pb=true;for(int d=0;d<n;d++){bool bad=false;if(a==b){if(d!=a)for(u s:S)if(pc(s&V[a]&V[d])>3)bad=true;}else if(pb||pc(y&V[d])>3)bad=true;if(!bad)P[a][b]|=(W)1<<d;}}
 rec(0,(((W)1)<<n)-1);if(atoi(v[3])==0){fprintf(stderr,"%d cands %zu cores\n",n,sol.size());mt19937 g(1);for(int i=0;i<atoi(v[4]);i++){auto&a=sol[g()%sol.size()];for(u s:S)printf("%u ",s);for(int j=0;j<9;j++)printf("%u ",V[a[j]]);puts("");}return 0;}
 ifstream L(v[4]);int RS=atoi(v[5]);int nl;L>>nl;vector<char>dead(sol.size(),0);for(int t=0;t<nl;t++){double thr;int m;L>>thr>>m;vector<array<int,4>>q(m);vector<double>w(m);vector<vector<int>>by(17);for(int i=0;i<m;i++){L>>w[i];for(int&x:q[i])L>>x;for(int x:q[i])by[x].push_back(i);}
  atomic<long>k0(0),k1(0);vector<thread>th;for(int z=0;z<9;z++)th.emplace_back([&,z]{mt19937 g(z+1);for(size_t s=z;s<sol.size();s+=9){u R[17];for(int i=0;i<8;i++)R[i]=S[i];for(int i=0;i<9;i++)R[8+i]=V[sol[s][i]];auto ev=[&]{double e=0;for(int i=0;i<m;i++)e+=w[i]*(3-pc(R[q[i][0]]&R[q[i][1]]&R[q[i][2]]&R[q[i][3]]));return e;};
    double e=ev();if(e<thr)k0++;double best=e;for(int r=0;r<RS&&best>=thr;r++){if(r)shuffle(R+8,R+17,g);double cur=ev();bool up=true;while(up&&cur>=thr){up=false;for(int a=8;a<17;a++)for(int b=8;b<a;b++){swap(R[a],R[b]);double x=ev();if(x<cur-1e-9)cur=x,up=true;else swap(R[a],R[b]);}}best=min(best,cur);}if(best<thr)k1++,dead[s]=1;}});for(auto&x:th)x.join();
  long un=0;for(char d:dead)un+=d;printf("lambda %d quads %d: same labels %.4f, relabelled %.4f, union %.4f\n",t,m,(double)k0/sol.size(),(double)k1/sol.size(),(double)un/sol.size());fflush(stdout);}}
