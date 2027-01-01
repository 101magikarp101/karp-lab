// value+grad of V_j = theta.F_j + m*[concave envelope at mean size a of max_{|y|=s} h(y)], h = beta.phi(y)
// phi: 7 row-t bins * 3 classes(d_i) ; minus 7 tau bins * 3 classes(d_y) ; B antisym 3
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
const int NB=24;static double T=0.03;extern "C" void setT(double x){T=x;}
struct Core{int k,w,m;double a;vector<u>y[18];u R[17];u cm[20];u trow[7];};
static vector<Core>C;
static int bin(int t){return min(9,max(3,t))-3;}static int cl(int d){return d<=10?0:d==11?1:2;}
extern "C" int load(int n,const int*k,const int*w,const u*R){C.assign(n,Core());vector<thread>th;atomic<int>q(0);for(int t=0;t<9;t++)th.emplace_back([&]{for(int j;(j=q++)<n;){Core&c=C[j];c.k=k[j];c.w=w[j];c.m=18-c.k;c.a=(197.-c.w-c.k)/c.m;memcpy(c.R,R+17*j,68);memset(c.cm,0,80);memset(c.trow,0,28);for(int i=0;i<17;i++){c.trow[bin(pc(c.R[i]))]|=1u<<i;for(int a=0;a<c.k;a++)if(c.R[i]>>a&1)c.cm[a]|=1u<<i;}
  vector<u>bad;for(int a=0;a<c.k;a++)for(int b=0;b<a;b++)for(int d=0;d<b;d++){u x=c.cm[a]&c.cm[b]&c.cm[d];if(pc(x)>3)bad.push_back(x);}
  for(u y=0;y<(1u<<17);y++){int s=pc(y);if(s<9||s>14)continue;bool ok=true;for(u b:bad)if(pc(b&y)>3){ok=false;break;}if(ok)c.y[s].push_back(y);}}});for(auto&x:th)x.join();return 0;}
static void phi(const Core&c,u y,int s,double*f,double wt){int ci=cl(c.k),cy=cl(s);for(int b=0;b<7;b++)f[7*ci+b]+=wt*pc(y&c.trow[b]);for(int a=0;a<c.k;a++)f[7*cy+bin(pc(y&c.cm[a]))]-=wt;
 // B antisym: 0:(10,11) 1:(10,12) 2:(11,12)
 if(ci!=cy){int lo=min(ci,cy),hi=max(ci,cy);int ix=lo==0?(hi==1?0:1):2;f[21+ix]+=ci<cy?wt:-wt;}}
extern "C" void evalv(const double*be,double*V,double*G){int n=C.size();vector<thread>th;atomic<int>q(0);for(int t=0;t<9;t++)th.emplace_back([&]{vector<double>h;for(int j;(j=q++)<n;){Core&c=C[j];double M[18];double g[18][NB];memset(g,0,sizeof g);int ci=cl(c.k);
  for(int s=9;s<=14;s++){M[s]=-1e9;auto&Y=c.y[s];if(Y.empty())continue;int cy=cl(s);h.resize(Y.size());double mx=-1e99;double B=0;if(ci!=cy){int lo=min(ci,cy),hi=max(ci,cy);int ix=lo==0?(hi==1?0:1):2;B=ci<cy?be[21+ix]:-be[21+ix];}
   for(size_t i=0;i<Y.size();i++){u y=Y[i];double v=B;for(int b=0;b<7;b++)v+=be[7*ci+b]*pc(y&c.trow[b]);for(int a=0;a<c.k;a++)v-=be[7*cy+bin(pc(y&c.cm[a]))];h[i]=v;mx=max(mx,v);}
   double S=0;for(double v:h)S+=exp((v-mx)/T);M[s]=mx+T*log(S);for(size_t i=0;i<Y.size();i++){double p=exp((h[i]-mx)/T)/S;if(p>1e-6)phi(c,Y[i],s,g[s],p);}}
  double best=-1e9;int b1=0,b2=0;double l1=1;for(int s=9;s<=14;s++)if(M[s]>-1e8)for(int r=s;r<=14;r++)if(M[r]>-1e8&&s<=c.a&&r>=c.a){double l=r==s?1:(r-c.a)/(r-s);double v=l*M[s]+(1-l)*M[r];if(v>best)best=v,b1=s,b2=r,l1=l;}
  double*gg=G+j*NB;if(best<-1e8){V[j]=-50;for(int i=0;i<NB;i++)gg[i]=0;continue;}V[j]=c.m*best;for(int i=0;i<NB;i++)gg[i]=c.m*(l1*g[b1][i]+(1-l1)*g[b2][i]);}});for(auto&x:th)x.join();}
