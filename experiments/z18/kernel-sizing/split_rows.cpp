// multilevel splitting: args k w theta.txt pop sweeps seed [dumpfile]; prints log10 P(pot>=0), mean/sd at level 0
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
double th[64];int K;double LIM=1e9;

const int NF=47;
static inline double ext(int t,int lo,int hi){return t<lo?1+(lo-t):t>hi?1+(t-hi):1;}
void feat(const array<u,17>&R,double*f){fill(f,f+NF,0.);int n=K;u c[20]={};for(int i=0;i<17;i++)for(int k=0;k<n;k++)if(R[i]>>k&1)c[k]|=1u<<i;
 auto cl=[](int d){return min(13,max(9,d))-9;};int dc[5]={},load=0;for(int a=0;a<n;a++){int d=pc(c[a])+1;dc[cl(d)]++;load+=d;}int kc=cl(K);f[0]=K-197/18.;f[1]=load-K*K;int ix=2;
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++,ix++){if(kc==a)f[ix]+=dc[b];if(kc==b)f[ix]-=dc[a];}
 auto zz=[](int t){return min(9,max(4,t))-4;};for(u r:R){int t=pc(r);if(t)f[12+6*kc+zz(t)]+=ext(t,4,9);}
 for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b){int d=cl(pc(c[a])+1),T=pc(c[a]&c[b])+1;f[12+6*d+zz(T)]-=ext(T,4,9)/T;}
 for(int i=0;i<17;i++)for(int j=0;j<i;j++){int t=pc(R[i]&R[j]);if(t)f[42+min(t,5)-1]+=ext(t,1,5)/3;}
 for(int a=0;a<n;a++)for(int b=0;b<a;b++){u y=c[a]&c[b];for(int d=0;d<b;d++){int m=pc(y&c[d])+1;f[42+min(m,5)-1]-=ext(m,1,5)/m;}}}
double pot(const array<u,17>&R){double f[NF];feat(R,f);double s=0;for(int i=0;i<NF;i++)s+=f[i]*th[i];return s;}
bool okrow(const array<u,17>&R,int i,u x){for(int a=0;a<17;a++)if(a!=i){u y=x&R[a];if(pc(y)<4)continue;for(int b=0;b<a;b++)if(b!=i&&pc(y&R[b])>3)return false;}return true;}
int main(int ac,char**v){K=atoi(v[1]);int w=atoi(v[2]);{ifstream f(v[3]);for(int i=0;i<64&&f>>th[i];i++);}int M=atoi(v[4]),SW=atoi(v[5]),seed=atoi(v[6]);if(ac>9)LIM=atof(v[9]);
 vector<vector<u>>bs(K+1);for(u x=0;x<(1u<<K);x++)bs[pc(x)].push_back(x);typedef array<u,17> A;vector<A>P(M);vector<double>V(M);
 auto par=[&](auto fn){vector<thread>th;for(int t=0;t<9;t++)th.emplace_back([&,t]{for(int i=t;i<M;i+=9)fn(i);});for(auto&x:th)x.join();};
 static int sg=0;auto sweep=[&](A&R,double&val,double lev,mt19937_64&g,int n){for(int s=0;s<n;s++){ if(g()%4){int i=g()%17,j=(g()&1)?i:g()%17,c=g()%K,d=g()%K;if(!(R[i]>>c&1)||(R[j]>>d&1))continue;A Q=R;Q[i]^=1u<<c;Q[j]^=1u<<d;if(!okrow(Q,j,Q[j]))continue;double q=pot(Q);if(q>=lev)R=Q,val=q;}
   else{int i=g()%17;auto&L=bs[pc(R[i])];vector<u>c;for(u x:L)if(okrow(R,i,x))c.push_back(x);A Q=R;Q[i]=c[g()%c.size()];double q=pot(Q);if(q>=lev)R=Q,val=q;}}};
 // init: grow by adding ones with swaps until weight w
 par([&](int i){mt19937_64 g(seed*1000003ull+i);A&R=P[i];for(;;){R.fill(0);int cw=0;long tries=0;while(cw<w&&tries<4000000){tries++;int r=g()%17,d=g()%K;if(R[r]>>d&1)continue;u x=R[r]|1u<<d;if(okrow(R,r,x)){R[r]=x;cw++;continue;}int j=g()%17,c=g()%K;if(R[j]>>c&1){A Q=R;Q[j]^=1u<<c;Q[r]|=1u<<d;if(okrow(Q,r,Q[r]))R=Q;}}if(cw==w)break;}V[i]=pot(R);});
 par([&](int i){mt19937_64 g(seed*77ull+i);sweep(P[i],V[i],-1e99,g,SW*6);});
 double mu=0,sd=0;for(double x:V)mu+=x;mu/=M;for(double x:V)sd+=(x-mu)*(x-mu);sd=sqrt(sd/M);double lp=0;int L=0;double ad=0;for(auto&R:P)for(int i=0;i<17;i++)for(int d=0;d<K;d++)if(!(R[i]>>d&1)&&okrow(R,i,R[i]|1u<<d))ad++;ad/=M;
 FILE*fo=ac>7?fopen(v[7],"wb"):nullptr;FILE*fm=ac>7?fopen((string(v[7])+".m").c_str(),"wb"):nullptr;int cntd=0;auto dump=[&](const A&R,double l){if(!fo)return;float b[NF+3];double f[NF];feat(R,f);b[0]=K;b[1]=w;b[2]=l;for(int i=0;i<NF;i++)b[i+3]=f[i];fwrite(b,4,NF+3,fo);fwrite(R.data(),4,17,fm);};int cap=ac>8?atoi(v[8]):40;mt19937_64 g0(seed);
 for(;L<80;L++){vector<double>S=V;sort(S.begin(),S.end());double lev=S[M*2/3];if(lev>=0)lev=0;vector<int>al;for(int i=0;i<M;i++)if(V[i]>=lev)al.push_back(i);if(al.empty())break;{int dn=0,tot=M-al.size();for(int i=0;i<M&&dn<cap;i++)if(V[i]<lev){dump(P[i],lp+log10((double)tot/M/min(tot,cap)));dn++;}}lp+=log10((double)al.size()/M);if(lev>=0){vector<A>Q;for(int i:al)Q.push_back(P[i]);P=Q;M=P.size();break;}if(S[M-1]<=lev+1e-9){for(int i=0;i<M&&i<cap;i++)dump(P[i],lp-log10(min(M,cap)));lp=-99;break;}if(lp<-LIM)  {for(int i=0;i<M&&i<cap;i++)dump(P[i],lp-log10(min(M,cap)));lp=-98;break;}vector<A>Q(M);vector<double>U(M);for(int i=0;i<M;i++){int j=i<(int)al.size()?al[i]:al[g0()%al.size()];Q[i]=P[j];U[i]=V[j];}P=Q;V=U;int sd2=++sg;par([&](int i){mt19937_64 g(seed*99ull+sd2*1000003ull+i);sweep(P[i],V[i],lev,g,SW);});}
 if(lp<-90||L>=80){printf("%d %d %.3f %.4f %d -99\n",K,w,mu,ad,L);}else{int n=min<int>(P.size(),3*cap);for(int i=0;i<n;i++)dump(P[i],lp-log10(n));printf("%d %d %.3f %.4f %d %.3f\n",K,w,mu,ad,L,lp);}if(fo){fclose(fo);fclose(fm);}}
