// Redistribute the symmetric difference of two lines. Rectangles using
// both lines see the same intersection. Those using just one depend
// only on its intersections with triples of the other sixteen lines.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Word = unsigned;
using Grid = array<Word,18>;
using Clock = chrono::steady_clock;
constexpr auto cost = []{
    array<int, 32> c{};
    for(int i=4;i<=18;i++) c[i]=i*(i-1)*(i-2)*(i-3)/24;
    return c;
}();

Grid transpose(Grid a) {
    Grid t{};
    for(int i=0;i<18;i++)
        for(Word b=a[i];b;b&=b-1) t[countr_zero(b)]|=1u<<i;
    return t;
}

int count44(const Grid &a) {
    int n=0;
    for(int i=0;i<18;i++) for(int j=0;j<i;j++)
        for(int k=0;k<j;k++) for(int l=0;l<k;l++)
            n+=cost[popcount(a[i]&a[j]&a[k]&a[l])];
    return n;
}

void save(const Grid &a, const string &file, int expected) {
    int w=0;
    for(auto r:a) w+=popcount(r);
    if(w!=197 || count44(a)!=expected || count44(transpose(a))!=expected) abort();
    ofstream out(file);
    for(auto r:a) {
        for(int j=0;j<18;j++) out<<((r>>j)&1);
        out<<'\n';
    }
    if(!out.flush()) abort();
}

struct Neighborhood {
    Word triples[560], shared, diff;
    int n=0;
    Neighborhood(const Grid& a, int i, int j) {
        shared=a[i]&a[j];
        diff=a[i]^a[j];
        Word other[16];
        int h=0;
        for(int k=0;k<18;k++) if(k!=i && k!=j) other[h++]=a[k];
        for(int k=0;k<16;k++) for(int l=0;l<k;l++) {
            Word u=other[k]&other[l]&(shared|diff);
            for(int m=0;m<l;m++){
                Word t=u&other[m];
                triples[n]=t;
                n+=popcount(t)>=4;
            }
        }
    }
    int score(Word x) const {
        Word y=x^diff;
        int total=0;
        #pragma omp simd reduction(+:total)
        for(int k=0;k<n;k++)
            total+=cost[popcount(x&triples[k])]+cost[popcount(y&triples[k])];
        return total;
    }
};

// Gumbel-max sampling over unordered row pairs. Fix one differing bit
// on its current side to avoid counting row permutations twice.
struct Search {
    mt19937 rng;
    Grid a{}, elite{};
    int energy=0, best=1000000;
    long long steps=0, moves=0, large=0;
    string file;
    double uniform() { return (rng()+0.5)/4294967296.; }
    void start() {
        array<int,324> cells;
        iota(cells.begin(),cells.end(),0);
        shuffle(cells.begin(),cells.end(),rng);
        a={};
        for(int i=0;i<197;i++) a[cells[i]/18]|=1u<<(cells[i]%18);
        energy=count44(a);
    }

    void step(double temp, double balance, bool check) {
        int i=rng()%18, j=(i+1+rng()%17)%18;
        Word d=a[i]^a[j];
        if(popcount(d)<2 || popcount(d)>12) return;
        Neighborhood hood(a,i,j);
        int old=hood.score(a[i]);
        Word fixed=d&-d;
        Word rest=d^fixed;
        Word base=hood.shared|(fixed&a[i]);
        int chosen=0;
        double low=1e30;
        Word winner=a[i];
        int distance=0;
        for(Word b=rest;;b=(b-1)&rest) {
            Word x=b|base;
            int gap=popcount(x)-popcount(x^d);
            if(abs(gap)<=2 || x==a[i]) {
                int s=hood.score(x);
                if(check) {
                    Grid t=a;
                    t[i]=x;
                    t[j]=x^d;
                    if(count44(t)!=energy+s-old) abort();
                }
                double value=s+balance*gap*gap/2+temp*log(-log(uniform()));
                if(value<low) {
                    low=value;
                    winner=x;
                    chosen=s;
                }
            }
            if(!b) break;
        }
        ++steps;
        if(winner==a[i]) return;
        ++moves;
        distance=popcount(winner^a[i]);
        large+=min(distance,popcount(d)-distance)>2;
        energy+=chosen-old;
        a[i]=winner;
        a[j]=winner^d;
        if(energy<best) {
            best=energy;
            elite=a;
            save(a,file,energy);
        }
    }
};

int main(int argc,char** argv) {
    if(argc!=6) {
        cerr<<"usage: pair seed seconds output balance cycle_steps (seconds=0 for self-test)\n";
        return 2;
    }
    Search s;
    s.rng.seed(stoul(argv[1]));
    int seconds=stoi(argv[2]);
    s.file=argv[3];
    double balance=stod(argv[4]);
    int cycle=stoi(argv[5]);
    if(cycle<=0 || seconds<0) return 2;
    auto start=Clock::now();
    auto elapsed=[&]{return chrono::duration<double>(Clock::now()-start).count();};
    int it=0;
    double temp=0;
    for(;s.best && (seconds? elapsed()<seconds : it<300);++it) {
        int pos=it%cycle;
        if(!pos) {
            if(it==0 || it/cycle%4==0 || s.best==1000000) s.start();
            else {
                s.a=s.elite;
                s.energy=s.best;
            }
        }
        if(it%32==0 || !pos) {
            double top=(it/cycle%4==0)?3.0:1.25;
            temp=top*pow(.08/top,double(pos)/cycle);
        }
        if(s.rng()&1) s.a=transpose(s.a);
        s.step(temp,balance,!seconds);
    }
    cout<<"seed "<<argv[1]<<" seconds "<<elapsed()<<" best "<<s.best
        <<" steps "<<s.steps<<" moves "<<s.moves<<" large "<<s.large<<endl;
    return 0;
}
