// exact simulation of Out.fin/choose (lowest first) on complete cores
#include <bits/stdc++.h>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
int main(int c,char**v){ifstream f(v[1]);int rev=atoi(v[2]),tr=atoi(v[3]);vector<u>S;for(u x=0;x<(1u<<17);x++)if(pc(x)==11)S.push_back(x);
 vector<u>P;for(int a=0;a<11;a++)for(int b=0;b<a;b++)P.push_back(1u<<a|1u<<b);
 array<u,17>R;map<int,int>H;double us=0,ks=0;int n=0;map<int,int>HE;
 while(true){bool e=false;for(auto&x:R)if(!(f>>x))e=true;if(e)break;n++;if(rev)reverse(R.begin(),R.end());
  vector<u>Z;int fields=0;for(int a=0;a<11;a++)for(int b=0;b<a;b++)for(int g=0;g<b;g++){u T=1u<<a|1u<<b|1u<<g,V=0;for(int r=0;r<17;r++)if((R[r]&T)==T)V|=1u<<r;if(pc(V)>=4)Z.push_back(V),fields++;HE[pc(V)]++;}
  vector<u>W;for(u T:P){u V=0;for(int r=0;r<17;r++)if((R[r]&T)==T)V|=1u<<r;W.push_back(V);}
  vector<u>U;for(u x:S){bool o=true;for(u V:Z)if(pc(V&x)>=4){o=false;break;}if(o)U.push_back(x);}us+=U.size();ks+=fields;
  int k=0;while(!U.empty()&&k<30){u I=U[0];auto first=[&](u J){for(size_t t=0;t<W.size();t++)if(pc(W[t]&J)>=4)return (int)t;return -1;};int g=first(I);
   for(int i=1;i<=tr&&i<(int)U.size();i++){u J=I&U[i];int h=first(J);if(h>=0)I=J,g=h;}
   if(g<0){k=99;break;}u V=W[g]&I,q=0;for(int i=0;i<4;i++){q|=V&-V;V&=V-1;}vector<u>N;for(u x:U)if((x&q)!=q)N.push_back(x);U=N;k++;}H[k]++;}
 printf("rev %d tries %d cores %d U %.1f kills %.1f:",rev,tr,n,us/n,ks/n);for(auto[a,b]:H)printf(" %d:%d",a,b);printf(" |");for(auto[a,b]:HE)printf(" %d:%.2f",a,double(b)/n);puts("");}
