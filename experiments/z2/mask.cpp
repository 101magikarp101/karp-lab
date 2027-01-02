// As rows.cpp, but each grid row is filled symbol by symbol with column masks. mode: order of symbols 0 fixed, 1 fewest candidates first
#include <bits/stdc++.h>
using namespace std;typedef unsigned u;
#define pc __builtin_popcount
const int N=21;int hole[6][6],ord_[6],maxstar,mode,sym1;long st_[8],picks[8];
struct S{u ag[21];u used[6];/*columns having symbol c*/u s1,s2;/*>=1, >=2 stars*/u eq;/*bit j: column j same prefix as j-1*/};
bool sol=false;void level(int lv,const S&s);
void row(int lv,const S&s,u left,u syms,int r,array<u,6>&ch){
  if(!syms){ // rest are stars
    u star=left;if(star&(maxstar==1?s.s1:s.s2))return; // canonical order inside equal prefixes
    int w[21];for(int j=0;j<N;j++)w[j]=6;for(int c=0;c<6;c++)for(u m=ch[c];m;m&=m-1)w[__builtin_ctz(m)]=c;
    u eq=0;for(int j=1;j<N;j++)if(s.eq>>j&1){if(w[j]<w[j-1])return;if(w[j]==w[j-1])eq|=1u<<j;}
    S n=s;n.eq=eq;for(int c=0;c<6;c++){n.used[c]|=ch[c];for(u m=ch[c];m;m&=m-1){int j=__builtin_ctz(m);n.ag[j]|=ch[c];}}
    n.s2|=n.s1&star;n.s1|=star;st_[lv]++;level(lv+1,n);return;}
  int b=-1,bn=99;for(int c=0;c<6;c++)if(syms>>c&1){int k=pc(left&~s.used[c]);if(k<4)return;if(b<0||(mode&&k<bn))b=c,bn=k;}
  // every remaining column needs a symbol or may be a star
  {int stars=pc(left)-4*pc(syms);u cov=0;for(int c=0;c<6;c++)if(syms>>c&1)cov|=~s.used[c];u dead=left&~cov;if(pc(dead)>stars||(dead&(maxstar==1?s.s1:s.s2)))return;
   if(pc(left&~(maxstar==1?s.s1:s.s2))<stars)return;}
  function<void(u,int,u)>pick=[&](u cand,int k,u got){if(sol)return;if(!k){ch[b]=got;row(lv,s,left&~got,syms&~(1u<<b),r,ch);ch[b]=0;return;}
    while(pc(cand)>=k){int j=__builtin_ctz(cand);cand&=cand-1;picks[lv]++;pick(cand&~s.ag[j],k-1,got|1u<<j);
      if(s.eq>>(j+1)&1&&0)cand&=~0u;}};
  pick(left&~s.used[b],4,0);}
void level(int lv,const S&s){if(lv==6){sol=true;return;}int r=ord_[lv];u sy=0;for(int c=0;c<6;c++)if(!hole[r][c])sy|=1u<<c;array<u,6>ch{};
  if(lv==0){int k=0;for(int c=0;c<6;c++)if(sy>>c&1){ch[c]=15u<<k;k+=4;}S t=s;row(0,t,((1u<<N)-1)&~((1u<<k)-1),0,r,ch);return;}
  row(lv,s,(1u<<N)-1,sy,r,ch);}
int main(int a,char**v){string k=v[1];if(k=="T"){for(int i=0;i<6;i++)hole[i][i]=1;maxstar=1;}else{maxstar=2;if(k=="A"){for(int i=0;i<4;i++)hole[i][i]=1;hole[4][5]=hole[5][4]=hole[5][5]=1;}else{for(int i=0;i<3;i++)hole[i][i]=1;hole[3][5]=hole[4][5]=hole[5][3]=hole[5][4]=1;}}
 for(int i=0;i<6;i++)ord_[i]=v[2][i]-'0';mode=atoi(v[3]);S s{};s.eq=(1u<<N)-2;
 auto t=chrono::steady_clock::now();level(0,s);printf("%s %s mode %d %s states",v[1],v[2],mode,sol?"SOLUTION":"none");for(int i=0;i<6;i++)printf(" %ld",st_[i]);printf(" picks");for(int i=0;i<6;i++)printf(" %ld",picks[i]);printf(" %.1fs\n",chrono::duration<double>(chrono::steady_clock::now()-t).count());}
