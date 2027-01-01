// cores (11 cols on 17 rows) -> exact max sums of k outside columns, k=1..4
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std;typedef unsigned u;
int main(int ac,char**v){ifstream f(v[1]);vector<vector<u>>C;string l;while(getline(f,l)){istringstream s(l);vector<u>r;u x;while(s>>x)r.push_back(x);C.push_back(r);}mt19937 g(1);shuffle(C.begin(),C.end(),g);int n=min<int>(atoi(v[2]),C.size());
 map<string,int>H;map<string,int>K;mutex m;atomic<int>nx{0};vector<thread>th;double s2=0,s3=0;for(int t=0;t<9;t++)th.emplace_back([&]{for(int i;(i=nx++)<n;){auto&c=C[i];
  vector<u>tr,pr;for(int x=0;x<11;x++)for(int y=0;y<x;y++){u w=c[x]&c[y];pr.push_back(w);for(int z=0;z<y;z++){u q=w&c[z];if(__builtin_popcount(q)>=4)tr.push_back(q);}}
  vector<u>Y;for(int p=17;p>=9;p--)for(u y=0;y<(1u<<17);y++)if(__builtin_popcount(y)==p){bool ok=true;for(u w:tr)if(__builtin_popcount(w&y)>=4){ok=false;break;}if(ok)Y.push_back(y);}
  int N=Y.size();auto pc=[&](u a,u b){u z=a&b;if(__builtin_popcount(z)<4)return true;for(u w:pr)if(__builtin_popcount(w&z)>=4)return false;return true;};
  // best k=2..4 sums by DFS, sizes desc
  int best[5]={0,N?__builtin_popcount(Y[0]):0,0,0,0};long c22=0,c33=0;
  auto tc=[&](u a,u b,u d){u z=a&b&d;if(__builtin_popcount(z)<4)return true;for(u w:c)if(__builtin_popcount(w&z)>=4)return false;return true;};
  for(int a=0;a<N;a++){int pa=__builtin_popcount(Y[a]);if(4*pa<=best[4]&&2*pa<22)break;vector<int>A;for(int b=a+1;b<N;b++){int pb=__builtin_popcount(Y[b]);if(pa+3*pb<=best[4]&&pa+pb<22&&pa+2*pb<33)break;if(pc(Y[a],Y[b])){A.push_back(b);best[2]=max(best[2],pa+pb);c22+=pa+pb>=22;}}
   for(size_t p=0;p<A.size();p++){int pb=__builtin_popcount(Y[A[p]]);if(pa+3*pb<=best[4]&&pa+2*pb<33)break;vector<int>B;for(size_t q=p+1;q<A.size();q++){int pd=__builtin_popcount(Y[A[q]]);if(pa+pb+2*pd<=best[4]&&pa+pb+pd<33)break;if(pc(Y[A[p]],Y[A[q]])&&tc(Y[a],Y[A[p]],Y[A[q]])){B.push_back(A[q]);best[3]=max(best[3],pa+pb+pd);c33+=pa+pb+pd>=33;}}
    for(size_t q=0;q<B.size();q++){int pd=__builtin_popcount(Y[B[q]]);for(size_t r=q+1;r<B.size();r++){int pe=__builtin_popcount(Y[B[r]]);if(pa+pb+pd+pe<=best[4])break;if(pc(Y[B[q]],Y[B[r]])&&tc(Y[a],Y[B[q]],Y[B[r]])&&tc(Y[A[p]],Y[B[q]],Y[B[r]])&&__builtin_popcount(Y[a]&Y[A[p]]&Y[B[q]]&Y[B[r]])<4){best[4]=pa+pb+pd+pe;break;}}}}}
  lock_guard<mutex>k(m);H[to_string(best[1])+" "+to_string(best[2])+" "+to_string(best[3])+" "+to_string(best[4])]++;s2+=c22;s3+=c33;if(!c22)K["no22"]++;if(!c33)K["no33"]++;if(best[4]<44)K["no44"]++;}});
 for(auto&x:th)x.join();vector<pair<int,string>>P;for(auto&[x,y]:H)P.push_back({y,x});sort(P.rbegin(),P.rend());for(int i=0;i<12&&i<(int)P.size();i++)printf("%s : %d\n",P[i].second.c_str(),P[i].first);printf("n %d avg pairs>=22 %.1f triples>=33 %.1f ",n,s2/n,s3/n);for(auto&[x,y]:K)printf("%s %d ",x.c_str(),y);puts("");}
