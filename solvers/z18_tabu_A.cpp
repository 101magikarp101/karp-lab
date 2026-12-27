// Sample one line, score all one-for-zero moves and retain short-term
// memory of both changed cells even across transpositions.
#define main pair_main_A
#include "z18_pair_A.cpp"
#undef main

struct Trial {
    Grid a;
    int score;
};

struct Worker {
    mt19937 rng;
    int memory[18][18]{};
    int best=100000;
    string file;
    vector<Trial> pool;
    int steps=0, accepted=0, kicks=0;
    double uniform(){return (rng()+.5)/4294967296.;}

    void offer(const Grid &a,int e) {
        if(e<best) {
            best=e;
            save(a,file,e);
        }
        for(auto &t:pool) {
            int diff=0;
            for(int i=0;i<18;i++) diff+=popcount(a[i]^t.a[i]);
            if(diff<=18) {
                if(e<t.score) t={a,e};
                return;
            }
        }
        if(pool.size()<8) pool.push_back({a,e});
        else {
            auto it=max_element(pool.begin(),pool.end(),[](auto &x,auto &y){return x.score<y.score;});
            if(e<it->score) *it={a,e};
        }
    }
};

struct Line {
    Word t[680];
    int n=0;
    Line(const Grid &a, int r) {
        Word other[17];
        int h=0;
        for(int i=0;i<18;i++) if(i!=r) other[h++]=a[i];
        for(int i=0;i<17;i++) for(int j=0;j<i;j++) {
            Word pair=other[i]&other[j];
            for(int k=0;k<j;k++) {
                Word u=pair&other[k];
                t[n]=u;
                n+=(popcount(u)>=4 && popcount(u&a[r])>=3);
            }
        }
    }
    int evaluate(Word x) const {
        int total=0;
        #pragma omp simd reduction(+:total)
        for(int k=0;k<n;k++) total+=cost[popcount(x&t[k])];
        return total;
    }
};

int main(int argc,char** argv) {
    if(argc!=7) {
        cerr<<"tabu seed seconds output tenure temperature balance\n";
        return 2;
    }
    Worker w;
    w.rng.seed(stoul(argv[1]));
    int seconds=stoi(argv[2]), tenure=stoi(argv[4]);
    w.file=argv[3];
    double target=stod(argv[5]), balance=stod(argv[6]);
    auto start=Clock::now();
    auto elapsed=[&]{return chrono::duration<double>(Clock::now()-start).count();};
    Grid a{};
    int e=0, low=0, stale=0;
    double temp=target;
    bool flip=false;
    int changes=0;
    for(int it=1;w.best && (seconds?elapsed()<seconds:it<=500);++it) {
        if(it==1 || stale>=4000) {
            if(w.pool.empty() || w.kicks%5==0) {
                Search s;
                s.rng.seed(w.rng());
                s.start();
                a=s.a;
            } else {
                a=w.pool[w.rng()%w.pool.size()].a;
                for(int k=0;k<4+w.kicks%12;k++) {
                    int r=w.rng()%18,c=w.rng()%18,b=w.rng()%18;
                    if(((a[r]>>b)^(a[r]>>c))&1) a[r]^=(1u<<b)|(1u<<c);
                }
            }
            ++w.kicks;
            flip=false;
            low=e=count44(a);
            stale=0;
            temp=target;
        }
        ++w.steps;
        ++stale;
        if(w.rng()&1) {
            a=transpose(a);
            flip=!flip;
        }
        int r=w.rng()%18;
        Line line(a,r);
        int old=line.evaluate(a[r]);
        Grid tr=transpose(a);
        auto lock=[&](int c)->int&{return flip?w.memory[c][r]:w.memory[r][c];};
        double value=-temp*log(-log(w.uniform()));
        Word chosen=0;
        int gain=0;
        for(Word x=a[r];x;x&=x-1) for(Word y=262143^a[r];y;y&=y-1) {
            int i=countr_zero(x),j=countr_zero(y);
            Word mask=(x&-x)|(y&-y);
            int delta=line.evaluate(a[r]^mask)-old;
            if(!seconds) {
                Grid test=a;
                test[r]^=mask;
                if(count44(test)!=e+delta) abort();
            }
            if(e+delta>=w.best && max(lock(i),lock(j))>=it) continue;
            int deg=popcount(tr[j])-popcount(tr[i])+1;
            double v=delta+balance*2*deg-temp*log(-log(w.uniform()));
            if(v<value) {
                value=v;
                chosen=mask;
                gain=delta;
            }
        }
        if(chosen) {
            ++w.accepted;
            ++changes;
            a[r]^=chosen;
            e+=gain;
            for(Word x=chosen;x;x&=x-1) lock(countr_zero(x))=it+tenure;
            if(e<low) {
                low=e;
                stale=0;
                w.offer(flip?transpose(a):a,e);
            }
        }
        if(it%128==0) {
            temp=clamp(temp*exp(.4*(.075-changes/128.)),.2*target,2.2*target);
            changes=0;
        }
    }
    cout<<"seed "<<argv[1]<<" seconds "<<elapsed()<<" best "<<w.best
        <<" steps "<<w.steps<<" moves "<<w.accepted<<" restarts "<<w.kicks<<endl;
    return 0;
}
