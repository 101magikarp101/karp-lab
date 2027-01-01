// unweighted certificate: zero-cap quads Z plus at most f cap-1 quads F such that no s-subset of 17 rows meets all of them
// then |y| <= 16-s + #(F in y), so the outside weighs at most m*(16-s)+|F|. args k W file restarts [certfile]: lines 's | Z masks | F masks'
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
int main(int c,char**v){int k=atoi(v[1]),W=atoi(v[2]);ifstream f(v[3]);int RS=atoi(v[4]);vector<array<u,17>>M;array<u,17>R;while(1){bool e=false;for(auto&x:R)if(!(f>>x))e=true;if(e)break;M.push_back(R);}
 vector<string>ce(M.size());vector<int>res(M.size(),99),al(M.size()),nz(M.size());atomic<int>q(0);vector<thread>th;for(int t=0;t<9;t++)th.emplace_back([&]{for(int j;(j=q++)<(int)M.size();){auto&R=M[j];int w=0;for(u x:R)w+=pc(x);int m=18-k,need=W-w-k;
  for(int s=5;s<=7;s++){int allow=need-1-m*(16-s);if(allow<0||allow>60)continue;vector<u>Z,F;for(int a=0;a<17;a++)for(int b=0;b<a;b++)for(int d=0;d<b;d++)for(int e=0;e<d;e++){int z=pc(R[a]&R[b]&R[d]&R[e]);u g=1u<<a|1u<<b|1u<<d|1u<<e;if(z==3)Z.push_back(g);else if(z==2)F.push_back(g);}
   vector<u>H;for(u x=0;x<(1u<<17);x++)if(pc(x)==s){bool o=true;for(u z:Z)if(!(z&x)){o=false;break;}if(o)H.push_back(x);}
   mt19937 g(j);int best=99;for(int r=0;r<RS&&best>allow;r++){vector<u>L=H,P;int n=0;while(!L.empty()&&n<=allow){vector<pair<int,u>>sc;for(u z:F){int h=0;for(u x:L)h+=!(x&z);sc.push_back({h,z});}sort(sc.rbegin(),sc.rend());if(!sc[0].first){n=99;break;}int p=r?min<int>(sc.size()-1,(int)(-log((g()%1000+1)/1000.)*1.5)):0;u z=sc[p].second;vector<u>N;for(u x:L)if(x&z)N.push_back(x);L=N;n++;P.push_back(z);}if(L.empty()&&n<best&&n<=allow){stringstream o;o<<s<<" |";for(u z:Z)o<<' '<<z;o<<" |";for(u z:P)o<<' '<<z;ce[j]=o.str();}best=min(best,n);}
   if(best<=allow&&best<res[j])res[j]=best,al[j]=allow,nz[j]=Z.size();}}});for(auto&x:th)x.join();
 int ok=0;map<int,int>h;double z=0;for(size_t j=0;j<M.size();j++)if(res[j]<99)ok++,h[res[j]]++,z+=nz[j];printf("%s at W=%d: certified %d/%zu, zero quads %.1f, extra quads:",v[3],W,ok,M.size(),z/max(1,ok));for(auto[a,b]:h)printf(" %d:%d",a,b);puts("");if(c>5){ofstream o(v[5]);for(size_t j=0;j<M.size();j++)if(ce[j].size()){for(u x:M[j])o<<x<<' ';o<<"| "<<ce[j]<<'\n';}}}
