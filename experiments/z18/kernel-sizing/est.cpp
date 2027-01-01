// Knuth estimate of log10(#classes) of K34-free families: args n sizes(desc string) N
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
int main(int ac,char**v){int n=atoi(v[1]);string s=v[2];int N=atoi(v[3]);int m=s.size();vector<vector<u>>bs(16);for(u x=0;x<(1u<<n);x++)bs[pc(x)].push_back(x);
 vector<vector<double>>S(9,vector<double>(m+1)),Q=S;vector<thread>th;
 for(int t=0;t<9;t++)th.emplace_back([&,t]{mt19937_64 g(t+1);for(int it=0;it<N/9;it++){map<int,vector<u>>C;for(char c:s)if(!C.count(c-'0'))C[c-'0']=bs[c-'0'];vector<u>R;double w=1;for(int i=0;i<m;i++){auto&L=C[s[i]-'0'];if(L.empty())break;w*=L.size();u x=L[g()%L.size()];S[t][i+1]+=w;Q[t][i+1]+=w*w;vector<u>X;for(u r:R)if(pc(r&x)>3)X.push_back(r&x);R.push_back(x);
   set<int>rem;for(int j=i+1;j<m;j++)rem.insert(s[j]-'0');for(auto&[k,A]:C)if(rem.count(k)){size_t q=0;for(u z:A){bool ok=true;for(u y:X)if(pc(z&y)>3){ok=false;break;}if(ok)A[q++]=z;}A.resize(q);}}}});
 for(auto&x:th)x.join();double lf=lgamma(n+1)/log(10);map<char,int>mu;int N2=N/9*9;double pk=-9;int pi=0;double last=-99,re=0;for(int i=1;i<=m;i++){mu[s[i-1]]++;double a=0,b=0;for(int t=0;t<9;t++)a+=S[t][i],b+=Q[t][i];a/=N2;b/=N2;double l=lf;for(auto&[c,k]:mu)l+=lgamma(k+1)/log(10);last=a>0?log10(a)-l:-99;re=a>0?sqrt(max(0.,b/(a*a)-1)/N2):0;if(last>pk)pk=last,pi=i;if(a<=0)break;if(i==8&&ac>4)printf("[k8 %.2f] ",last);}
 printf("n=%d %s: log10 %.2f (rel %.2f) peak %.2f at %d\n",n,v[2],last,re,pk,pi);}
