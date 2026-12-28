// Fixed-margin parallel tempering. Each update samples an unordered
// row pair then a checkerboard switch or no change by noisy descent.
#define main pair_driver
#include "z18_pair_A.cpp"
#undef main

struct Chain {
    Grid a{};
    int energy{};
};
Grid realize(int rows,int cols,mt19937 &rng) {
    auto profile=[](int n) {
        array<int,18> d;
        d.fill(11);
        fill_n(d.begin(),n,12);
        fill_n(d.end()-n-1,n+1,10);
        return d;
    };
    Grid a{};
    auto d=profile(cols);
    array<int,18> order;
    iota(order.begin(),order.end(),0);
    int i=0;
    for(int r:profile(rows)) {
        shuffle(order.begin(),order.end(),rng);
        stable_sort(order.begin(),order.end(),[&](int x,int y){return d[x]>d[y];});
        for(int k=0;k<r;k++) {
            int j=order[k];
            a[i]|=1u<<j;
            if(--d[j]<0) abort();
        }
        ++i;
    }
    for(int k=0;k<500;k++) {
        int x=rng()%18,y=rng()%18;
        Word l=a[x]&~a[y],r=a[y]&~a[x];
        if(!l || !r) continue;
        auto bit=[&](Word m) {
            for(int t=rng()%popcount(m);t;t--) m&=m-1;
            return m&-m;
        };
        Word mask=bit(l)|bit(r);
        a[x]^=mask;
        a[y]^=mask;
    }
    return a;
}

int main(int argc,char **argv) {
    if(argc!=6) {
        cerr<<"switch seed seconds output row12 col12\n";
        return 2;
    }
    mt19937 rng(stoul(argv[1]));
    auto uniform=[&](){return (rng()+.5)/4294967296.;};
    int seconds=stoi(argv[2]),rows=stoi(argv[4]),cols=stoi(argv[5]);
    if(min(rows,cols)<0 || max(rows,cols)>8 || seconds<0) return 2;
    auto start=Clock::now();
    auto elapsed=[&]{return chrono::duration<double>(Clock::now()-start).count();};
    constexpr double temp[]={.43,.55,.66,.78,.91,1.07,1.27,1.55};
    Chain p[8];
    int best=1000000;
    long steps=0,moves=0,exchanges=0,attempts=0;
    for(int sweep=0;best && (seconds?elapsed()<seconds:sweep<3);sweep++) {
        for(int h=0;h<8 && best;h++) {
            auto &[a,e]=p[h];
            if(sweep%3000==0) {
                a=realize(rows,cols,rng);
                e=count44(a);
            }
            for(int k=0;k<48 && best;k++) {
                ++steps;
                int i=rng()%18,j=(i+1+rng()%17)%18;
                Neighborhood hood(a,i,j);
                int old=hood.score(a[i]);
                double value=-temp[h]*log(-log(uniform()));
                int delta=0;
                Word move=0;
                for(Word l=a[i]&~a[j];l;l&=l-1)
                    for(Word r=a[j]&~a[i];r;r&=r-1) {
                        Word mask=(l&-l)|(r&-r);
                        int d=hood.score(a[i]^mask)-old;
                        if(!seconds) {
                            auto b=a;
                            b[i]^=mask;
                            b[j]^=mask;
                            if(count44(b)!=e+d) abort();
                        }
                        double score=d-temp[h]*log(-log(uniform()));
                        if(score<value) {
                            value=score;
                            delta=d;
                            move=mask;
                        }
                    }
                moves+=move!=0;
                a[i]^=move;
                a[j]^=move;
                e+=delta;
                if(e<best) {
                    best=e;
                    save(a,argv[3],e);
                }
            }
        }
        for(int i=sweep%2;i<7;i+=2) {
            ++attempts;
            if(log(uniform())<(1/temp[i]-1/temp[i+1])*(p[i].energy-p[i+1].energy)) {
                swap(p[i],p[i+1]);
                ++exchanges;
            }
        }
    }
    cout<<"seed "<<argv[1]<<" seconds "<<elapsed()<<" best "<<best<<" steps "<<steps
        <<" moves "<<moves<<" exchanges "<<exchanges<<"/"<<attempts<<endl;
}
