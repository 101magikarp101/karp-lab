// Fixed trace symmetric search. Swap two entries of a line and
// simultaneously perform the transposed swap.
#define main pair_main
#include "z18_pair_A.cpp"
#undef main

struct Term {Word triple,common;};
struct Score {
    Term terms[680];
    int n=0;
    bool loop;
    Score(const Grid& a,int r) {
        Word bit=1u<<r, old=a[r]&~bit;
        loop=a[r]&bit;
        for(int i=0;i<18;i++) if(i!=r)
        for(int j=0;j<i;j++) if(j!=r)
        for(int k=0;k<j;k++) if(k!=r) {
            Word m=a[i]&a[j]&a[k]&~bit;
            Word t=(1u<<i)|(1u<<j)|(1u<<k);
            int h=popcount(m&old);
            if((h>=3 && popcount(m)>=4) ||
               (loop && h>=2 && popcount(t&old)>=2))
                terms[n++]={t,m};
        }
    }
    int operator()(Word x) const {
        int ans=0;
        for(int i=0;i<n;i++) {
            auto [t,m]=terms[i];
            int k=popcount(m&x);
            // Rectangles using just row r or just column r occur in
            // transposed pairs. Those using both require a diagonal one.
            ans+=2*cost[k];
            if(loop && !(t&~x)) ans+=cost[k+1]-cost[k];
        }
        return ans;
    }
};

int main(int argc,char** argv) {
    if(argc!=5) return 2;
    Search s;
    s.rng.seed(stoul(argv[1]));
    int d=stoi(argv[2]), steps=stoi(argv[3]);
    if(d<1 || d>17 || !(d&1) || steps<0) return 2;
    vector<pair<int,int>> edges;
    for(int i=0;i<18;i++) for(int j=0;j<i;j++) edges.emplace_back(i,j);
    auto& a=s.a;
    int e=0,best=100000;
    auto start=Clock::now();
    for(int it=0;it<(steps?steps:1000) && best;it++) {
        if(it%30000==0) {
            a={};
            for(int i=0;i<d;i++) a[i]=1u<<i;
            shuffle(edges.begin(),edges.end(),s.rng);
            for(int h=0;h<(197-d)/2;h++) {
                auto [i,j]=edges[h];
                a[i]|=1u<<j;
                a[j]|=1u<<i;
            }
            e=count44(a);
        }
        int r=s.rng()%18;
        Word bit=1u<<r,old=a[r]&~bit,move=0;
        Score score(a,r);
        int before=score(old),gain=0;
        double heat=2.25-2.1*(it%3000)/3000.;
        auto noise=[&]{return -heat*log(-log(s.uniform()));};
        double low=noise();
        auto apply=[&](Word m) {
            a[r]^=m;
            for(Word x=m;x;x&=x-1) a[countr_zero(x)]^=bit;
        };
        for(Word x=old;x;x&=x-1)
        for(Word y=262143^(old|bit);y;y&=y-1) {
            Word m=(x&-x)|(y&-y);
            int delta=score(old^m)-before;
            if(!steps) {
                apply(m);
                if(e+delta!=count44(a)) abort();
                apply(m);
            }
            double val=delta+noise();
            if(val<low) {low=val; move=m; gain=delta;}
        }
        apply(move);
        e+=gain;
        if(e<best) save(a,argv[4],best=e);
    }
    cout<<argv[1]<<" trace "<<d<<" best "<<best<<" seconds "<<chrono::duration<double>(Clock::now()-start).count()<<endl;
}
