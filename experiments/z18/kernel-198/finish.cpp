// picks (lowest first), then a weighted clique bound on the members left. heur6 file room first SM
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;typedef unsigned u;typedef vector<u> V;
#define pc __builtin_popcount
static V S,P2,P3;static atomic<long> pt(0),wt(0);
static int test(const V&W,u J){for(size_t t=0;t<W.size();t++)if(pc(W[t]&J)>=4)return t;return -1;}
static bool cq(const V&l,const vector<int>&w,int i,const V&W,vector<char> al,int k){for(;i<(int)l.size();i++)if(al[i]){if(k<w[i])return false;vector<char>b=al;for(size_t j=i+1;j<l.size();j++)if(al[j]){pt++;if(test(W,l[i]&l[j])>=0)b[j]=0;}if(!cq(l,w,i+1,W,b,k-w[i]))return false;}return true;}
int main(int c,char**v){ifstream f(v[1]);int room=atoi(v[2]),from=atoi(v[3]),SM=atoi(v[4]);for(u x=0;x<(1u<<17);x++)if(pc(x)==11)S.push_back(x);for(int a=0;a<11;a++)for(int b=0;b<a;b++){P2.push_back(1u<<a|1u<<b);for(int d=0;d<b;d++)P3.push_back(1u<<a|1u<<b|1u<<d);}
 vector<array<u,17>>C;array<u,17>R;for(;;){bool e=false;for(auto&x:R)if(!(f>>x)){e=true;break;}if(e)break;C.push_back(R);}map<int,long>H;mutex mx;atomic<size_t>q(0);vector<thread>th;ofstream bad("bad.txt");
 for(int t=0;t<9;t++)th.emplace_back([&]{for(size_t i;(i=q++)<C.size();){auto r=C[i];V W,Z;for(u T:P2){u x=0;for(int k=0;k<17;k++)if((r[k]&T)==T)x|=1u<<k;W.push_back(x);}for(u T:P3){u x=0;for(int k=0;k<17;k++)if((r[k]&T)==T)x|=1u<<k;Z.push_back(x);}
  V U;for(u x:S)if(test(Z,x)<0)U.push_back(x);int k=0,got=99;for(;;){if(k>=from&&(int)U.size()<=SM){vector<int>w;for(u z:U){int n=1;for(int a=0;a<17;a++)if(!(z>>a&1)){wt++;n+=test(Z,z|1u<<a)<0;}w.push_back(n);}if(cq(U,w,0,W,vector<char>(U.size(),1),room-k)){got=k;break;}}if(k==room||U.empty())break;
   u I=U[0];int g=test(W,I);if(g<0)break;for(int i=1;i<=5&&i<(int)U.size();i++){u J=I&U[i];int h=test(W,J);if(h>=0)I=J,g=h;}u v=W[g]&I,q=0;for(int i=0;i<4;i++){q|=v&-v;v&=v-1;}V N;for(u x:U)if((x&q)!=q)N.push_back(x);U=N;k++;}
  lock_guard<mutex>l(mx);H[got]++;if(got==99){for(u x:r)bad<<x<<' ';bad<<'\n';}}});for(auto&t:th)t.join();
 printf("room %d from %d SM %d: picks before the finish:",room,from,SM);for(auto[a,n]:H)printf(" %d:%ld",a,n);printf("  pair tests %ld weight tests %ld\n",pt.load(),wt.load());}
