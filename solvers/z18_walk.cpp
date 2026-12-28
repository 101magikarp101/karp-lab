// Resample an entire line while maintaining K44 avoidance.
// Reservoir sample uniformly within each size before choosing a size.
#define main pair_main
#include "z18_pair_A.cpp"
#undef main

struct Lines {
    Word ban[18][18][18]{};
    Word choice[19]{};
    int count[19]{}, high=0;
    mt19937& rng;
    Lines(const Grid& a,int r,mt19937& rng):rng(rng) {
        for(int i=0;i<18;i++) if(i!=r)
        for(int j=0;j<i;j++) if(j!=r)
        for(int k=0;k<j;k++) if(k!=r) {
            Word m=a[i]&a[j]&a[k];
            if(popcount(m)<4) continue;
            for(Word x=m;x;x&=x-1)
            for(Word y=x&(x-1);y;y&=y-1)
            for(Word z=y&(y-1);z;z&=z-1)
                ban[countr_zero(x)][countr_zero(y)][countr_zero(z)]|=z&(z-1);
        }
        high=max(0,popcount(a[r]));
        visit(0,262143);
    }
    void visit(Word used,Word pool) {
        int d=popcount(used);
        if(d>=high-2) {
            high=max(high,d);
            if(rng()%++count[d]==0) choice[d]=used;
        }
        while(pool && d+popcount(pool)>=high-2) {
            int j=countr_zero(pool);
            pool&=pool-1;
            Word next=pool;
            for(Word x=used;x;x&=x-1)
            for(Word y=x&(x-1);y;y&=y-1)
                next&=~ban[countr_zero(x)][countr_zero(y)][j];
            visit(used|(1u<<j),next);
        }
    }
};
int main(int argc,char** argv) {
    if(argc!=5) return 2;
    Search s;
    s.rng.seed(stoul(argv[1]));
    int steps=stoi(argv[2]),w=0,best=0,moves=0;
    auto& a=s.a;
    auto start=Clock::now();
    ifstream in(argv[3]);
    for(auto& row:a) for(int j=0;j<18;j++) {
        char c;
        if(!(in>>c) || (c!='0' && c!='1')) return 2;
        if(c=='1') {row|=1u<<j;w++;}
    }
    if(count44(a)) return 2;
    for(int it=0;it<steps;it++) {
        if(s.rng()&1) a=transpose(a);
        int r=s.rng()%18;
        Lines q(a,r,s.rng);
        int d=q.high;
        if(w-popcount(a[r])+d<197) {
            double p=.32*(1.-(it%500)/500.);
            if(d && s.uniform()<p) {
                d--;
                if(d && s.uniform()<p) d--;
            }
        }
        if(!q.count[d]) abort();
        w+=d-popcount(a[r]);
        moves+=a[r]!=q.choice[d];
        a[r]=q.choice[d];
        if(it%100==0 && count44(a)) abort();
        if(w>best) {
            best=w;
            if(best>=197) {
                for(auto& x:a) while(w>197 && x) { x&=x-1; w--; }
                save(a,argv[4],0);
                break;
            }
        }
    }
    cout<<argv[1]<<" best "<<best<<" end "<<w<<" moves "<<moves<<" seconds "<<chrono::duration<double>(Clock::now()-start).count()<<endl;
}
