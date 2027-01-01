// LNS for pair structures. args da db tau secs kappa3(int, weight = 3*(wA+wB) - kappa3*common) threads
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned u;typedef unsigned long long U;
#define pc __builtin_popcount
int main(int ac,char**v){int da=atoi(v[1]),db=atoi(v[2]),tau=atoi(v[3]);double secs=atof(v[4]);int k3=atoi(v[5]),NT=atoi(v[6]);int n=da+db-tau;u A=(1u<<da)-1,B=((1u<<db)-1)<<(da-tau),I=A&B;int sz=1<<n,nw=sz/64;
 vector<int>wt(sz);int mx=0;for(int x=0;x<sz;x++)wt[x]=3*(pc(x&A)+pc(x&B))-k3*pc(x&I),mx=max(mx,wt[x]);
 vector<vector<U>>lev(mx+1);for(int x=0;x<sz;x++)if(wt[x]>=mx*55/100){auto&l=lev[wt[x]];if(l.empty())l.assign(nw,0);l[x>>6]|=1ull<<(x&63);}
 static const U lo[6]={0x5555555555555555ull,0x3333333333333333ull,0x0F0F0F0F0F0F0F0Full,0x00FF00FF00FF00FFull,0x0000FFFF0000FFFFull,0x00000000FFFFFFFFull};
 vector<vector<int>>fr(NT,vector<int>(300,0));vector<long>its(NT);vector<int>bst(NT);vector<thread>th;
 for(int t=0;t<NT;t++)th.emplace_back([&,t]{mt19937_64 g(t*1237+tau*17+da+db*5);auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
  vector<U>f(nw);vector<u>r;
  auto fill=[&](){ // add best row
    fill_n(f.begin(),nw,0);int m=r.size();for(int a=0;a<m;a++)for(int b=0;b<a;b++){u y=r[a]&r[b];if(pc(y)<4)continue;for(int c=0;c<b;c++){u z=y&r[c];if(pc(z)>=4)
       {if(pc(z)==4)f[z>>6]|=1ull<<(z&63);else{for(u s=z;s;s=(s-1)&z)if(pc(s)==4)f[s>>6]|=1ull<<(s&63);}}}}
    for(int b=0;b<6&&b<n;b++)for(int i=0;i<nw;i++)f[i]|=(f[i]&lo[b])<<(1<<b);
    for(int b=6;b<n;b++){int s=1<<(b-6);for(int i=0;i<nw;i++)if(i&s)f[i]|=f[i^s];}
    for(int L=mx;L>=0;L--){auto&l=lev[L];if(l.empty())continue;int c=0;static thread_local vector<int>cand;cand.clear();int off=g()%nw;for(int i0=0;i0<nw&&c<64;i0++){int i=(i0+off)%nw;U w=l[i]&~f[i];while(w){cand.push_back(i*64+__builtin_ctzll(w));w&=w-1;c++;}}if(c){if(g()%12==0&&L>2)continue;r.push_back(cand[g()%cand.size()]);return;}}r.push_back(0);};
  auto score=[&](const vector<u>&q){int s=0;for(size_t i=2;i<q.size();i++)s+=wt[q[i]];return s;};
  while(el()<secs){r={A,B};while(r.size()<18)fill();int cur=score(r),best=cur;double T=2.0;long stall=0;while(stall<4000&&el()<secs){its[t]++;auto old=r;int k=1+g()%4;for(int i=0;i<k;i++){int j=2+g()%(r.size()-2);r.erase(r.begin()+j);}while(r.size()<18)fill();int s=score(r);
     int w=0,o=0;for(int i=2;i<18;i++)w+=pc(r[i]&I),o+=pc(r[i]&A)+pc(r[i]&B);if(o>fr[t][w])fr[t][w]=o;
     if(s>best)best=s,stall=0;else stall++;if(s>=cur||exp((s-cur)/T)>(g()>>11)*0x1p-53)cur=s;else r=old;}
    bst[t]=max(bst[t],best);}});
 for(auto&x:th)x.join();printf("%d %d %d",da,db,tau);for(int w=0;w<300;w++){int b=0;for(int t=0;t<NT;t++)b=max(b,fr[t][w]);if(b>0&&w>=7*tau)printf(" %d:%d",w,b);}printf(" | best3");for(int t=0;t<NT;t++)printf(" %d",bst[t]);long s=0;for(long x:its)s+=x;printf(" it %ld\n",s);}
