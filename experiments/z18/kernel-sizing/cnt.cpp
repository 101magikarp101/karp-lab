// log10 #classes of K44-free a x b with weight w, by ratio method from w=0. args a b wmax sweeps seed
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
int a,b;
static bool ok(const u*R,int r,int j){u b1=1u<<j,y=R[r]&~b1;u s[20];int k=0;for(int i=0;i<a;i++)if(i!=r&&(R[i]&b1)){u x=R[i]&y;if(pc(x)>=3)s[k++]=x;}
 for(int i=0;i<k;i++)for(int p=i+1;p<k;p++){u z=s[i]&s[p];if(pc(z)<3)continue;for(int t=p+1;t<k;t++)if(pc(z&s[t])>=3)return false;}return true;}
int main(int c,char**v){a=atoi(v[1]);b=atoi(v[2]);int W=atoi(v[3]);int SW=atoi(v[4]);int T=9;vector<vector<double>>A(T,vector<double>(W+1,0));vector<thread>th;
 for(int t=0;t<T;t++)th.emplace_back([&,t]{mt19937_64 g(t*77+atoi(v[5]));u R[20]={};int n=a*b;for(int w=0;w<=W;w++){ // equilibrate
   int mv=SW*n;long ad=0;int sm=0;for(int m=0;m<mv;m++){int r=g()%a,j=g()%b,r2=g()%a,j2=g()%b;if((R[r]>>j&1)&&!(R[r2]>>j2&1)){R[r]^=1u<<j;if(ok(R,r2,j2))R[r2]|=1u<<j2;else R[r]^=1u<<j;}
     if(m>mv/5&&m%(4*n)==0){sm++;for(int i=0;i<a;i++)for(int k=0;k<b;k++)if(!(R[i]>>k&1)&&ok(R,i,k))ad++;}}
   A[t][w]=sm?(double)ad/sm:0;if(w<W){bool done=false;for(long q=0;q<20000000;q++){int r=g()%a,j=g()%b;if(!(R[r]>>j&1)){if(ok(R,r,j)){R[r]|=1u<<j;done=true;break;}int r2=g()%a,j2=g()%b;if(R[r2]>>j2&1){R[r2]^=1u<<j2;if(ok(R,r,j))R[r]|=1u<<j;else R[r2]|=1u<<j2;}}}if(!done)return;}}});
 for(auto&x:th)x.join();double l=-(lgamma(a+1)+lgamma(b+1))/log(10);printf("%dx%d:",a,b);for(int w=0;w<=W;w++){if(w>=W-9)printf(" %d:%.1f",w,l);double s=0;for(int t=0;t<T;t++)s+=A[t][w];s/=T;if(s<=0)break;l+=log10(s/(w+1));}puts("");}
