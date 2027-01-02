// Row-by-row search. 21 outside columns; for grid row r a word w_r over {allowed cells c} + '*': each allowed cell 4 times.
// Case T (triangle): cells all (r,c), r!=c; one * per row; the six *s lie in different columns.
// Case E: 7 holes, margins (1,1,1,1,1,2): rows with 5 cells have one *, the row with 4 cells has five *s, in all a column has <=2 *.
// Two columns agree in at most one place; symbols in a column differ. Counts nodes per level; columns with equal prefix are interchangeable.
#include <bits/stdc++.h>
using namespace std;
int R=6,N=21;int hole[6][6];long cnt[8];long lim=2000000000;vector<vector<int>>w;int maxstar;int ord[6];
int st[21];unsigned agree[21];/*bit j: already agrees with col j*/ unsigned used[21];
bool sol=false;
void level(int lv);
void fill(int lv,int j,array<int,7>&left,vector<int>&cur){if(sol)return;if(j==N){cnt[lv]++;
   // commit
   auto sa=vector<unsigned>(agree,agree+21);auto su=vector<unsigned>(used,used+21);auto ss=vector<int>(st,st+21);
   for(int i=0;i<N;i++){if(cur[i]==6)st[i]++;else used[i]|=1u<<cur[i];for(int k=0;k<N;k++)if(k!=i&&cur[i]<6&&cur[i]==cur[k])agree[i]|=1u<<k;}
   w.push_back(cur);level(lv+1);w.pop_back();copy(sa.begin(),sa.end(),agree);copy(su.begin(),su.end(),used);copy(ss.begin(),ss.end(),st);return;}
 bool same=j>0;if(same)for(auto&v:w)if(v[j]!=v[j-1]){same=false;break;}
 for(int c=same?cur[j-1]:0;c<7;c++){if(!left[c])continue;if(c<6){if(used[j]>>c&1)continue;bool ok=true;for(int i=0;i<j;i++)if(cur[i]==c&&(agree[j]>>i&1)){ok=false;break;}if(!ok)continue;}else if(st[j]>=maxstar)continue;
  left[c]--;cur.push_back(c);fill(lv,j+1,left,cur);cur.pop_back();left[c]++;}}
void level(int lv){if(lv==R){if(R==6){sol=true;puts("SOLUTION");}return;}int r=ord[lv];array<int,7>left;int s=0;for(int c=0;c<6;c++){left[c]=hole[r][c]?0:4;s+=left[c];}left[6]=N-s;vector<int>cur;fill(lv,0,left,cur);}
int main(int a,char**v){string k=v[1];if(k=="T"){for(int i=0;i<6;i++)hole[i][i]=1;maxstar=1;}
 else{maxstar=2;if(k=="A"){for(int i=0;i<4;i++)hole[i][i]=1;hole[4][5]=hole[5][4]=hole[5][5]=1;}else{for(int i=0;i<3;i++)hole[i][i]=1;hole[3][5]=hole[4][5]=hole[5][3]=hole[5][4]=1;}}
 iota(ord,ord+6,0);if(a>2)for(int i=0;i<6;i++)ord[i]=v[2][i]-'0';if(a>3)R=atoi(v[3]);level(0);printf("%s rows %d order %s:",v[1],R,a>2?v[2]:"012345");for(int i=0;i<6;i++)printf(" %ld",cnt[i]);puts(sol?" SOLUTION/stop":" none");}
