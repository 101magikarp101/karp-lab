// Sawtooth penalty continuation. A single conditional update samples
// swaps, additions and deletions, including the unchanged line.
#define Z18_TABU_LIBRARY
#include "z18_tabu_A.cpp"

int main(int argc,char**argv) {
    if(argc!=7) {
        cerr<<"flex seed seconds output min_lambda max_lambda period\n";
        return 2;
    }
    Worker w;
    w.rng.seed(stoul(argv[1]));
    int seconds=stoi(argv[2]), period=stoi(argv[6]);
    if(seconds<0 || period<100) return 2;
    w.file=argv[3];
    double lo=stod(argv[4]),hi=stod(argv[5]);
    auto start=Clock::now();
    auto elapsed=[&]{return chrono::duration<double>(Clock::now()-start).count();};
    int minima[5]={99999,99999,99999,99999,99999},visits[5]={};
    Grid a{};
    int deficit=0,e=0;
    for(int it=0;w.best && (seconds?elapsed()<seconds:it<1000);it++) {
        if(it%(5*period)==0) {
            if(w.pool.empty() || w.kicks%4==0) {
                Search s;
                s.rng.seed(w.rng());
                s.start();
                a=s.a;
            } else {
                a=w.pool[w.rng()%w.pool.size()].a;
            }
            ++w.kicks;
            deficit=0;
            e=count44(a);
            if(e<w.best) w.offer(a,e);
            if(!e) break;
        }
        double phase=double(it%period)/period;
        double lambda=lo+(hi-lo)*min(1.,phase*1.35);
        double heat=1.22-.97*phase;
        bool flip=w.rng()&1;
        if(flip) a=transpose(a);
        int r=w.rng()%18;
        Line line(a,r);
        int old=line.evaluate(a[r]);
        double vmin=-heat*log(-log(w.uniform()));
        Word move=0;
        int gain=0,change=0;
        auto consider=[&](Word mask,int d) {
            int delta=line.evaluate(a[r]^mask)-old;
            if(!seconds) {
                Grid b=a;
                b[r]^=mask;
                if(count44(b)!=e+delta) abort();
            }
            double v=delta+lambda*d-heat*log(-log(w.uniform()));
            if(v<vmin) {
                vmin=v;
                move=mask;
                gain=delta;
                change=d;
            }
        };
        Word zeros=262143^a[r];
        for(Word x=a[r];x;x&=x-1) {
            if(deficit<4) consider(x&-x,1);
            for(Word y=zeros;y;y&=y-1) consider((x&-x)|(y&-y),0);
        }
        if(deficit) for(Word y=zeros;y;y&=y-1) consider(y&-y,-1);
        a[r]^=move;
        if(flip) a=transpose(a);
        ++w.steps;
        w.accepted+=move!=0;
        e+=gain;
        deficit+=change;
        ++visits[deficit];
        if(e<minima[deficit]) {
            minima[deficit]=e;
            if(count44(a)!=e) abort();
        }
        if(move && !deficit && e<=w.best+2) w.offer(a,e);
    }
    cout<<"seed "<<argv[1]<<" seconds "<<elapsed()<<" best "<<w.best<<" steps "<<w.steps
        <<" moves "<<w.accepted<<" minima:visits";
    for(int i=0;i<=4;i++) cout<<" "<<minima[i]<<":"<<visits[i];
    cout<<endl;
}
