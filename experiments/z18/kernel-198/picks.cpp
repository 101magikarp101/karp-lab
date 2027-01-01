// restarts of the lowest-first rule: start i puts the members of U that contain row i first. heur2 file room
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;typedef unsigned u;typedef vector<u> V;
#define pc __builtin_popcount
static V S,S10,P2;static int ALT=getenv("ALT")?1:0;
// at each pick: first member of U (those with row s first), then up to tr more members that keep four common rows
int low(V U,const V&W,int tr,int s,int room){int k=0;if(s>=0)stable_partition(U.begin(),U.end(),[&](u x){return x>>s&1;});while(!U.empty()){if(k>=room)return 99;u I=U[0];auto first=[&](u J){for(size_t t=0;t<W.size();t++)if(pc(W[t]&J)>=4)return (int)t;return -1;};int g=first(I);if(g<0)return 99;
  for(int i=1;i<=tr&&i<(int)U.size();i++){u J=I&U[i];int h=first(J);if(h>=0)I=J,g=h;}u v=W[g]&I,q=0;for(int i=0;i<4;i++){q|=v&-v;v&=v-1;}V N;for(u x:U)if((x&q)!=q)N.push_back(x);U=N;k++;}return k;}
static int SM=getenv("SM")?atoi(getenv("SM")):11;static atomic<long> pt(0);
int cq(const V&l,size_t i,const V&W,vector<char> al,int k){ // members i.. still allowed: at most k pairwise compatible?
  for(;i<l.size();i++)if(al[i]){if(!k)return 0;vector<char>b=al;for(size_t j=i+1;j<l.size();j++)if(al[j]){pt++;bool conf=false;for(u w:W)if(pc(w&l[i]&l[j])>=4){conf=true;break;}if(conf)b[j]=0;}if(!cq(l,i+1,W,b,k-1))return 0;}return 1;}
int low2(V U,const V&W,int tr,int s,int room){int k=0;if(s>=0)stable_partition(U.begin(),U.end(),[&](u x){return x>>s&1;});while((int)U.size()>SM){if(k>=room)return 99;u I=U[0];auto first=[&](u J){for(size_t t=0;t<W.size();t++)if(pc(W[t]&J)>=4)return (int)t;return -1;};int g=first(I);if(g<0)return 99;
  for(int i=1;i<=tr&&i<(int)U.size();i++){u J=I&U[i];int h=first(J);if(h>=0)I=J,g=h;}u v=W[g]&I,q=0;for(int i=0;i<4;i++){q|=v&-v;v&=v-1;}V N;for(u x:U)if((x&q)!=q)N.push_back(x);U=N;k++;}return cq(U,0,W,vector<char>(U.size(),1),room-k)?k:99;}
int main(int c,char**v){ifstream f(v[1]);int room=atoi(v[2]);for(u x=0;x<(1u<<17);x++){if(pc(x)==11)S.push_back(x);if(pc(x)==10)S10.push_back(x);}for(int a=0;a<11;a++)for(int b=0;b<a;b++)P2.push_back(1u<<a|1u<<b);
 vector<array<u,17>>C;array<u,17>R;for(;;){bool e=false;for(auto&x:R)if(!(f>>x)){e=true;break;}if(e)break;C.push_back(R);}
 map<int,long>H,T,R10;long need10=0,picks=0;mutex mx;atomic<size_t>q(0);vector<thread>th;ofstream bad("bad.txt");for(int t=0;t<9;t++)th.emplace_back([&]{map<int,long>h,tt,r10;long nn=0,pp=0;for(size_t i;(i=q++)<C.size();){auto r=C[i];V Z,W,Tr;
  for(int a=0;a<17;a++)for(int b=0;b<a;b++)for(int e=0;e<b;e++){u x=r[a]&r[b]&r[e];if(pc(x)>=3)Tr.push_back(1u<<a|1u<<b|1u<<e);for(int d=0;d<e;d++)if(pc(x&r[d])==3)Z.push_back(1u<<a|1u<<b|1u<<e|1u<<d);}
  for(u T:P2){u x=0;for(int k=0;k<17;k++)if((r[k]&T)==T)x|=1u<<k;W.push_back(x);}V U;for(u x:S){bool o=true;for(u k:Z)if((k&x)==k){o=false;break;}if(o)U.push_back(x);}
  int s=-1,k=99;for(;s<17;s++){k=ALT?low2(U,W,5,s,room):low(U,W,5,s,room);if(k<99)break;}tt[s+1]++;h[k]++;pp+=min(k,7);if(k==99){lock_guard<mutex>l(mx);for(u x:r)bad<<x<<' ';bad<<'\n';}
  if(k>room-2){nn++;bool g=false;for(u x:S10){bool o=true;for(u k:Tr)if((k&x)==k){o=false;break;}if(o){g=true;break;}}r10[g]++;}}
  lock_guard<mutex>l(mx);for(auto[k,n]:h)H[k]+=n;for(auto[k,n]:tt)T[k]+=n;for(auto[k,n]:r10)R10[k]+=n;need10+=nn;picks+=pp;});for(auto&t:th)t.join();
 printf("cores %zu picks:",C.size());for(auto[k,n]:H)printf(" %d:%ld",k,n);printf("\n starts used:");for(auto[k,n]:T)printf(" %d:%ld",k,n);printf("\n cores that need the hit-column test %ld, with a ten-set left %ld, picks in all %ld, pair tests %ld\n",need10,R10[1],picks,pt.load());}
