// per survivor core: |Y_w| for outside columns, compat pairs, cliques reaching the needed weight
#include <bits/stdc++.h>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
int main(int c,char**v){int k=atoi(v[1]);ifstream f(v[2]);array<u,17>R;vector<array<double,12>>st;int n=0;double tot[12]={};int hist12=0,few=0,tri0=0,q0=0;
 int w=0;while(1){bool e=false;for(auto&x:R)if(!(f>>x))e=true;if(e)break;n++;w=0;for(u x:R)w+=pc(x);int need=197-w-k,m=18-k;int top=m-3; // best 4 of m columns
  int n4=(need*4+m-1)/m,n3=(need*3+m-1)/m,n2=(need*2+m-1)/m,n1=(need+m-1)/m;
  vector<u>cm;for(int a=0;a<k;a++){u x=0;for(int i=0;i<17;i++)if(R[i]>>a&1)x|=1u<<i;cm.push_back(x);}
  vector<u>bad3;for(int a=0;a<k;a++)for(int b=0;b<a;b++)for(int d=0;d<b;d++){u x=cm[a]&cm[b]&cm[d];if(pc(x)>3)bad3.push_back(x);}
  vector<u>p2;for(int a=0;a<k;a++)for(int b=0;b<a;b++){u x=cm[a]&cm[b];if(pc(x)>3)p2.push_back(x);}
  vector<u>Y;int mn=n4-3*17;int cnt[18]={};int lo=n1-2;for(u y=0;y<(1u<<17);y++)if(pc(y)>=lo){bool o=true;for(u b:bad3)if(pc(b&y)>3){o=false;break;}if(o){Y.push_back(y);cnt[pc(y)]++;}}
  sort(Y.begin(),Y.end(),[](u a,u b){return pc(a)>pc(b);});int N=Y.size();
  auto comp=[&](u a,u b){u x=a&b;if(pc(x)<4)return true;for(u p:p2)if(pc(p&x)>3)return false;return true;};
  vector<u>H;for(u y:Y)if(pc(y)>=n1)H.push_back(y);int h=H.size();vector<vector<char>>A(h,vector<char>(h));long e2=0,t3=0,q4=0;for(int a=0;a<h;a++)for(int b=0;b<a;b++)A[a][b]=A[b][a]=comp(H[a],H[b]),e2+=A[a][b];
  auto three=[&](u a,u b,u d){u x=a&b&d;for(u y:cm)if(pc(x&y)>3)return false;return true;};
  for(int a=0;a<h;a++)for(int b=0;b<a;b++)if(A[a][b])for(int d=0;d<b;d++)if(A[a][d]&&A[b][d]&&three(H[a],H[b],H[d])){t3++;for(int g=0;g<d;g++)if(A[a][g]&&A[b][g]&&A[d][g]&&three(H[a],H[b],H[g])&&three(H[a],H[d],H[g])&&three(H[b],H[d],H[g])&&pc(H[a]&H[b]&H[d]&H[g])<4)q4++;}
  tot[0]+=cnt[n1-1];tot[1]+=cnt[n1];tot[2]+=cnt[n1+1];tot[3]+=cnt[n1+2];tot[4]+=e2;tot[5]+=t3;tot[6]+=q4;tot[7]+=bad3.size();if(cnt[n1+1]+cnt[n1+2])hist12++;if(h<4)few++;if(!t3)tri0++;if(q4)q0++;
  if(n==1)printf("w=%d need %d over %d: n1=%d n2=%d n3=%d n4=%d\n",w,need,m,n1,n2,n3,n4);}
 printf("n=%d avg |Y|: size n1-1 %.1f, n1 %.1f, n1+1 %.2f, n1+2 %.3f | pairs %.1f triples %.2f quads %.3f | triples of cols >3 rows %.1f | frac has>n1 %.3f, <4 y %.3f, no triple %.3f, has quad %.4f\n",n,tot[0]/n,tot[1]/n,tot[2]/n,tot[3]/n,tot[4]/n,tot[5]/n,tot[6]/n,tot[7]/n,1.*hist12/n,1.*few/n,1.*tri0/n,1.*q0/n);}
