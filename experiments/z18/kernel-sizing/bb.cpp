// Knuth probe of B&B tree size. args k theta N(probes) FW
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
double th[64];int K;double phi[20],qr[20],al[24],C0;
int main(int ac,char**v){K=atoi(v[1]);{ifstream f(v[2]);for(int i=0;i<47;i++)f>>th[i];}int N=atoi(v[3]),FW=atoi(v[4]);
 auto cl=[](int d){return min(13,max(9,d))-9;};int kc=cl(K);auto q=[&](int t){if(t<=0)return 0.;int z=min(9,max(4,t))-4;double e=t<4?1+(4-t):t>9?1+(t-9):1;return th[12+z]*e;};
 for(int t=0;t<=K;t++)qr[t]=q(t);for(int p=0;p<=17;p++)phi[p]=2*q(p+1)/(p+1); // unordered pair counted twice
 auto A=[&](int a,int b){int ix=2;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,ix++){if(i==a&&j==b)return th[ix];if(i==b&&j==a)return -th[ix];}return 0.;};
 C0=th[0]*(K-197/18.);for(int c=0;c<=17;c++){int d=c+1;al[c]=th[1]*(d-K)+A(kc,cl(d));}
 // envelopes: phi convexify (lower hull), al concavify (upper hull) on 0..17
 auto hull=[&](double*f,int s){vector<int>h;for(int i=0;i<=17;i++){while(h.size()>1){int a=h[h.size()-2],b=h.back();if(s*((f[b]-f[a])*(i-a)-(f[i]-f[a])*(b-a))>=0)h.pop_back();else break;}h.push_back(i);}for(size_t j=0;j+1<h.size();j++)for(int i=h[j];i<=h[j+1];i++)f[i]=f[h[j]]+(f[h[j+1]]-f[h[j]])*(i-h[j])/(h[j+1]-h[j]);};
 double ph[20],ah[24];copy(phi,phi+18,ph);copy(al,al+18,ah);hull(ph,1);hull(ah,-1);
 if(getenv("V")){for(int p=0;p<12;p++)printf("%d:%.2f/%.2f ",p,phi[p],ph[p]);puts("");for(int c=4;c<=15;c++)printf("%d:%.2f/%.2f ",c,al[c],ah[c]);printf("C %.2f q:",C0);for(int t=3;t<=10;t++)printf(" %.2f",qr[t]);puts("");}
 int np=K*(K-1)/2;vector<vector<int>>prs(1<<K);int id[16][16];{int z=0;for(int a=0;a<K;a++)for(int b=0;b<a;b++)id[a][b]=z++;}for(u x=0;x<(1u<<K);x++)for(int a=0;a<K;a++)if(x>>a&1)for(int b=0;b<a;b++)if(x>>b&1)prs[x].push_back(id[a][b]);
 vector<u>all;for(int p=min(K,11);p>=3;p--)for(u x=0;x<(1u<<K);x++)if(pc(x)==p)all.push_back(x);
 mutex mu;vector<double>S(18),S2(18);vector<long>cnt(18);vector<thread>T;
 for(int t=0;t<9;t++)T.emplace_back([&,t]{mt19937_64 g(t+1);vector<double>s(18),s2(18);vector<long>cn(18);vector<double>w;
  for(int it=0;it<N/9;it++){vector<u>R,KK=all;vector<int>p(np,0),cc(K,0);double lw=-lgamma(K+1);int last=99,mult=0;
   for(int m=0;;m++){ // bound at this node
     int n=17-m;vector<double>P(np),Q(K);double rate=m?0:0;for(int e=0;e<np;e++)P[e]=p[e]+(5.5-p[e]>0?5.5-p[e]:0);for(int c=0;c<K;c++)Q[c]=max<double>(cc[c],10);vector<double>G(np),H(K);double best=1e99,cst=0;w.resize(KK.size());vector<double>bw;double bc=0,bm=0;
     // mixture averages
     vector<double>mp(np,0),mc(K,0);
     if(n>0&&KK.empty()){best=-1;break;}
     for(int f=0;f<(n?FW:1);f++){cst=C0;for(u r:R)cst+=qr[pc(r)];auto sl=[&](double*h,double x){int a=min(16,max(0,(int)floor(x)));double fr=x-a;double s0=h[a+1]-h[a];double s1=a<16?h[a+2]-h[a+1]:s0,sm=a>0?h[a]-h[a-1]:s0;return fr<.5?sm*(.5-fr)+s0*(.5+fr):s0*(1.5-fr)+s1*(fr-.5);};
       for(int e=0;e<np;e++){G[e]=sl(ph,P[e]);double mn=1e99;for(int a=p[e];a<=min(17,p[e]+n);a++)mn=min(mn,ph[a]-G[e]*a);cst-=mn+G[e]*p[e];}
       for(int c=0;c<K;c++){H[c]=sl(ah,Q[c]);double mx=-1e99;for(int a=cc[c];a<=min(17,cc[c]+n);a++)mx=max(mx,ah[a]-H[c]*a);cst+=mx+H[c]*cc[c];}
       double M=-1e99;int bi=0;for(size_t i=0;i<KK.size();i++){u x=KK[i];double z=qr[pc(x)];for(int e:prs[x])z-=G[e];for(u y=x;y;y&=y-1)z+=H[__builtin_ctz(y)];w[i]=z;if(z>M)M=z,bi=i;}
       double U=cst+n*(n?M:0);if(U<best){best=U;bw=w;bc=cst;bm=M;}if(best<-1e-9)break;if(!n)break;
       double ga=2./(f+2);for(auto&z:mp)z*=1-ga;for(auto&z:mc)z*=1-ga;for(int e:prs[KK[bi]])mp[e]+=ga;for(u y=KK[bi];y;y&=y-1)mc[__builtin_ctz(y)]+=ga;
       for(int e=0;e<np;e++)P[e]=p[e]+n*mp[e];for(int c=0;c<K;c++)Q[c]=cc[c]+n*mc[c];}
     if(best<-1e-9)break;double W=exp(lw);s[m]+=W;s2[m]+=W*W;cn[m]++;if(!n)break;
     vector<int>ch;for(size_t i=0;i<KK.size();i++)if(pc(KK[i])<=last&&bc+bw[i]+(n-1)*bm>=-1e-9)ch.push_back(i);if(ch.empty())break;int i=ch[g()%ch.size()];u x=KK[i];lw+=log(ch.size());if(pc(x)==last)mult++;else mult=1,last=pc(x);lw-=log(mult);
     vector<u>X;for(u r:R)if(pc(r&x)>3)X.push_back(r&x);R.push_back(x);for(int e:prs[x])p[e]++;for(u y=x;y;y&=y-1)cc[__builtin_ctz(y)]++;size_t z=0;for(u y:KK){if(pc(y)>last)continue;bool ok=true;for(u a:X)if(pc(a&y)>3){ok=false;break;}if(ok)KK[z++]=y;}KK.resize(z);}}
  lock_guard<mutex>l(mu);for(int i=0;i<18;i++)S[i]+=s[i],S2[i]+=s2[i],cnt[i]+=cn[i];});
 for(auto&x:T)x.join();int NN=N/9*9;printf("k=%d probes %d:",K,NN);double tot=0;for(int m=0;m<18;m++){double a=S[m]/NN;tot+=a;printf(" %d:%.1f(%ld)",m,a>0?log10(a):-9.,cnt[m]);}printf(" total %.2f\n",log10(tot));}
