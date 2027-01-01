// Knuth estimate of classes of j columns (subsets of 17 rows, sizes given) with any 4 sharing <=2 rows, pair off-penalty budget
// args: sizes(comma) lo hi budget N : pair overlap outside [lo,hi] costs 1 (each unit), total <= budget
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
int main(int c,char**v){vector<int>sz;{stringstream s(v[1]);string t;while(getline(s,t,','))sz.push_back(stoi(t));}int lo=atoi(v[2]),hi=atoi(v[3]);double B=atof(v[4]);long N=atol(v[5]);int m=sz.size();vector<vector<u>>bs(18);for(u x=0;x<(1u<<17);x++)bs[pc(x)].push_back(x);
 vector<vector<double>>S(9,vector<double>(m+1)),Q=S;vector<thread>th;double lf=lgamma(18.);
 for(int t=0;t<9;t++)th.emplace_back([&,t]{mt19937_64 g(t+5);for(long it=t;it<N;it+=9){vector<u>C;double lw=0,cost=0;C.push_back((1u<<sz[0])-1);lw=lgamma(18.)-lgamma(sz[0]+1.)-lgamma(18.-sz[0]);S[t][1]+=1;vector<u>P2,P3;
   for(int j=1;j<m;j++){vector<pair<u,double>>ok;for(u x:bs[sz[j]]){double k=cost;bool o=true;for(u y:C){int z=pc(x&y);k+=z<lo?lo-z:z>hi?z-hi:0;if(k>B){o=false;break;}}if(!o)continue;for(u y:P3)if(pc(x&y)>2){o=false;break;}if(o)ok.push_back({x,k});}
    if(ok.empty())break;auto[x,k]=ok[g()%ok.size()];lw+=log(ok.size());cost=k;for(u y:P2)if(pc(y&x)>2)P3.push_back(y&x);for(u y:C)P2.push_back(x&y);C.push_back(x);double w=exp(lw-lf);S[t][j+1]+=w;Q[t][j+1]+=w*w;}}});
 for(auto&x:th)x.join();printf("%s [%d,%d] B=%g:",v[1],lo,hi,B);double ls=0;map<int,int>mu;for(int i=1;i<=m;i++){mu[sz[i-1]]++;double a=0,b=0;for(int t=0;t<9;t++)a+=S[t][i],b+=Q[t][i];a/=N;b/=N;double l=0;for(auto&[x,k]:mu)l+=lgamma(k+1.);if(a>0)printf(" %d:%.1f%s",i,log10(a)-l/log(10),sqrt(max(0.,b/(a*a)-1)/N)>.3?"?":"");}puts("");}
