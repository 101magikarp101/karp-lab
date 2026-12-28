// Sorted deletion prefixes. Count individually available insertions only.
#include <array>
#include <fstream>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <algorithm>
#include <vector>
#include <set>
#include <ctime>
using namespace std;
using Mask = uint64_t;
struct Hole {
    Mask full=0, hit[196]{}, suffix[197]{};
    array<int,15> edge[64];
    struct Entry { Mask m; int budget, value; };
    static constexpr unsigned slots=32768;
    Entry cache[slots];

    // Maximum suffix start allowing a cover with at most t positions.
    // Cache collisions only evict entries. Try positions in descending
    // order so an earlier dominating choice also has a better index.
    int limit(Mask m,int t) {
        if(!m) return 196;
        if(!t) return -1;
        Entry& entry=cache[(m*11400714819323198485ULL)>>49];
        if(entry.m==m && entry.budget==t) return entry.value;
        int best=-1;
        const auto& row=edge[countr_zero(m)];
        Mask options[15];
        int n=0;
        for(int i=14;i>=0;--i) {
            int p=row[i];
            if(p<=best) break;
            Mask rest=m & ~hit[p];
            if(!rest) { best=p; break; }
            if(t==1) continue;
            bool redundant=false;
            for(int j=0;j<n;++j)
                if(!(options[j] & ~rest)) { redundant=true; break; }
            if(redundant) continue;
            options[n++]=rest;
            best=max(best,min(p,limit(rest,t-1)));
        }
        entry={m,t,best};
        return best;
    }
} holes[128];
struct Live { int h; Mask m; };
uint64_t counts[129], nodes[10];
int threshold, original[18], ones[196], zeros[128], deletion[10];
uint64_t attempts, valid;
ofstream logsets;
int depth, firstRoot=0, lastRoot=196;
vector<int> roots;

// Scan one representative as the smallest deletion from each orbit.
// The ordering puts each orbit in a contiguous interval. A symmetry
// carrying the smallest deletion to its representative preserves all
// earlier orbits, so it cannot introduce an earlier deletion.
void arrange(const char* path,int id[18][18]) {
    ifstream maps(path);
    vector<array<int,196>> group;
    int tr;
    while(maps>>tr) {
        array<int,18> a,b;
        for(auto* v:{&a,&b}) {
            for(int& i:*v) if(!(maps>>i) || i<0 || i>=18) throw runtime_error("bad map");
            if(set<int>(v->begin(),v->end()).size()!=18) throw runtime_error("not a permutation");
        }
        array<int,196> perm;
        for(int i=0;i<18;++i) for(int j=0;j<18;++j) if(id[i][j]>=0) {
            int r=a[i],c=b[j];
            if(tr) swap(r,c);
            if(id[r][c]<0) throw runtime_error("not a symmetry");
            perm[id[i][j]]=id[r][c];
        }
        group.push_back(perm);
    }
    if(group.empty()) throw runtime_error("missing maps");
    int order[196],n=0;
    fill_n(order,196,-1);
    for(int i=0;i<196;++i) if(order[i]<0) {
        roots.push_back(n);
        vector<int> orbit{i};
        order[i]=n++;
        for(size_t j=0;j<orbit.size();++j) for(const auto& g:group) {
            int x=g[orbit[j]];
            if(order[x]<0) {
                order[x]=n++;
                orbit.push_back(x);
            }
        }
    }
    for(int i=0;i<18;++i) for(int j=0;j<18;++j)
        if(id[i][j]>=0) id[i][j]=order[id[i][j]];
    cout<<"orbit roots "<<roots.size()<<" range ["<<firstRoot<<","<<min(lastRoot,int(roots.size()))<<")"<<endl;
}
void simultaneous(const Live* live,int n) {
    int row[18];
    copy_n(original,18,row);
    for(int x:deletion) if(x>=0) row[x/18]&=~(1<<(x%18));
    if(logsets) {
        for(int x:deletion) if(x>=0) logsets<<x<<" ";
        logsets<<"|";
        for(int j=0;j<n;++j) logsets<<" "<<zeros[live[j].h];
        logsets<<'\n';
    }
    auto choose=[&](auto&& self,int pos,int need)->void {
        if(need) {
            for(int j=pos;j<=n-need;++j) {
                int x=zeros[live[j].h];
                row[x/18]|=1<<(x%18);
                self(self,j+1,need-1);
                row[x/18]&=~(1<<(x%18));
            }
            return;
        }
        ++attempts;
        for(int i=0;i<18;++i) for(int j=0;j<i;++j)
        for(int k=0;k<j;++k) for(int l=0;l<k;++l)
            if(popcount(unsigned(row[i]&row[j]&row[k]&row[l]))>=4) return;
        if(!valid++) for(int r:row) {
            for(int j=0;j<18;++j) cerr<<((r>>j)&1);
            cerr<<'\n';
        }
    };
    choose(choose,0,threshold);
}
void visit(int start,int left,const Live* live,int n) {
    ++nodes[left];
    if (!left) { ++counts[n]; if(logsets.is_open()) simultaneous(live,n); return; }
    Live next[128];
    for (int p=start;p<=196-left;++p) {
        if(left==depth && !roots.empty()) {
            auto it=lower_bound(roots.begin(),roots.end(),p);
            int index=it-roots.begin();
            if(it==roots.end() || *it!=p || index<firstRoot || index>=lastRoot) continue;
            cout<<"root "<<index<<" position "<<p<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
        int k=0;
        for (int i=0;i<n;++i) {
            if (k+n-i<threshold) break;
            auto [h,m]=live[i];
            Hole& z=holes[h];
            m &= ~z.hit[p];
            if ((m & ~z.suffix[p+1])) continue;
            if (left==1 ? m!=0 : z.limit(m,left-1)<=p) continue;
            next[k++]={h,m};
        }
        deletion[left]=ones[p];
        if (k>=threshold) visit(p+1,left-1,next,k);
    }
}
int main(int argc,char** argv) {
    if (argc!=3 && argc!=4 && argc!=7) throw runtime_error("depth threshold [sets-file [maps begin end]] < benchmark");
    if(argc>=4) {
        logsets.open(argv[3]);
        if(!logsets) return 2;
    }
    fill_n(deletion,10,-1);
    int d=stoi(argv[1]);
    threshold=stoi(argv[2]);
    if (d<0 || d>9 || threshold<1 || threshold>128) return 2;
    int id[18][18],a=0,b=0;
    for(auto& row:id) for(int& x:row) {
        char ch;
        if(!(cin>>ch) || (ch!='1' && ch!='0')) return 2;
        x=ch=='1'?a++:~b++;
    }
    if(a!=196 || b!=128) return 2;
    depth=d;
    if(argc==7) {
        firstRoot=stoi(argv[5]);
        lastRoot=stoi(argv[6]);
        if(firstRoot<0 || firstRoot>=lastRoot || !depth) return 2;
        arrange(argv[4],id);
        if(firstRoot>=int(roots.size())) return 2;
    }
    for(int x=0;x<324;++x) {
        int p=id[x/18][x%18];
        if(p<0) zeros[~p]=x;
        else { ones[p]=x; original[x/18]|=1<<(x%18); }
    }
    int edges=0;
    for(unsigned s=0;s<(1u<<18);++s) if(popcount(s)==4) {
        int common=0, missing[18]{};
        for(int i=0;i<18;++i) {
            for(int j=0;j<18;++j) if((s>>j&1) && id[i][j]<0) ++missing[i];
            common+=!missing[i];
        }
        if(common>3) return 2;
        if(common!=3) continue;
        for(int i=0;i<18;++i) if(missing[i]==1) {
            int j=0;
            while(!(s>>j&1) || id[i][j]>=0) ++j;
            Hole& z=holes[~id[i][j]];
            int e=popcount(z.full),t=0;
            if(e==64) return 2;
            Mask bit=Mask(1)<<e;
            z.full|=bit;
            ++edges;
            for(int r=0;r<18;++r) if(!missing[r] || r==i)
                for(int c=0;c<18;++c) if((s>>c&1) && id[r][c]>=0) {
                    int p=id[r][c];
                    z.hit[p]|=bit;
                    z.edge[e][t++]=p;
                }
            if(t!=15) return 2;
            sort(z.edge[e].begin(),z.edge[e].end());
        }
    }
    Live root[128];
    int n=0,mincost=65;
    for(int h=0;h<128;++h) {
        auto& z=holes[h];
        for(int p=195;p>=0;--p) z.suffix[p]=z.suffix[p+1]|z.hit[p];
        int c=0; while(c<=d && z.limit(z.full,c)<0) ++c;
        mincost=min(mincost,c);
        if(c<=d) root[n++]={h,z.full};
    }
    cout<<"edges "<<edges<<" min (capped at d+1) "<<mincost<<" eligible "<<n<<endl;
    if(n>=threshold) visit(0,d,root,n);
    for(int i=threshold;i<=128;++i) if(counts[i]) cout<<i<<" -> "<<counts[i]<<'\n';
    if(argc>=4) cout<<"attempts "<<attempts<<" valid "<<valid<<endl;
    cout<<"nodes by remaining budget";
    for(int i=0;i<=d;++i) cout<<" "<<nodes[i];
    cout<<endl;
}
