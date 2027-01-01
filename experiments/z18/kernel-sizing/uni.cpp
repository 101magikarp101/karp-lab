// importance-weighted random 7^8 6^9 cores -> columns (weight col first)
#include <bits/stdc++.h>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
int main(int ac,char**v){mt19937_64 g(5);int N=atoi(v[1]);vector<u>b[2];for(u x=0;x<2048;x++){if(pc(x)==7)b[0].push_back(x);if(pc(x)==6)b[1].push_back(x);}
 vector<pair<double,vector<u>>>P;for(int it=0;it<N;it++){auto C0=b[0],C1=b[1];vector<u>R;double w=0;for(int i=0;i<17;i++){auto&L=i<8?C0:C1;if(L.empty())break;w+=log(L.size());u x=L[g()%L.size()];vector<u>X;for(u r:R)if(pc(r&x)>3)X.push_back(r&x);R.push_back(x);for(auto*A:{&C0,&C1}){size_t q=0;for(u z:*A){bool ok=true;for(u y:X)if(pc(z&y)>3){ok=false;break;}if(ok)(*A)[q++]=z;}A->resize(q);}}if(R.size()==17)P.push_back({w,R});}
 double m=0;for(auto&p:P)m=max(m,p.first);vector<double>W;for(auto&p:P)W.push_back(exp(p.first-m));discrete_distribution<int>d(W.begin(),W.end());set<int>S;for(int i=0;i<400;i++)S.insert(d(g));fprintf(stderr,"%zu complete, %zu resampled\n",P.size(),S.size());
 for(int i:S){auto&R=P[i].second;for(int c=0;c<11;c++){u y=0;for(int r=0;r<17;r++)y|=(R[r]>>c&1)<<r;printf("%u ",y);}puts("");}}
