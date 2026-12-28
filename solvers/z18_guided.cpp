// Guided local search. Charge recurring violating quadruples extra
// within each block, then transpose and forget the penalties.
#define main pair_main
#include "z18_pair_A.cpp"
#undef main

int penalty[1<<18];
int main(int argc,char** argv) {
    if(argc!=6) return 2;
    Search s;
    s.rng.seed(stoul(argv[1]));
    int blocks=stoi(argv[2]),increment=stoi(argv[3]),period=stoi(argv[4]);
    int best=100000;
    auto t=Clock::now();
    for(int block=0;block<blocks && best;block++) {
        if(block%500==0) s.start();
        auto& a=s.a;
        a=transpose(a);
        int energy=count44(a);
        vector<Word> dirty;
        for(int step=0;step<period;step++) {
            if(step%16==0) {
                int e=0;
                for(int i=0;i<18;i++) for(int j=0;j<i;j++)
                for(int k=0;k<j;k++) for(int l=0;l<k;l++) {
                    int v=cost[popcount(a[i]&a[j]&a[k]&a[l])];
                    if(!v) continue;
                    Word q=(1u<<i)|(1u<<j)|(1u<<k)|(1u<<l);
                    if(!penalty[q]) dirty.push_back(q);
                    penalty[q]+=increment;
                    e+=v;
                }
                if(e!=energy) abort();
                if(e<best) save(a,argv[5],best=e);
                if(!best) break;
            }
            int r=s.rng()%18;
            Word old=a[r];
            struct Term {Word mask; int weight;};
            Term terms[680];
            int n=0;
            for(int i=0;i<18;i++) if(i!=r)
            for(int j=0;j<i;j++) if(j!=r)
            for(int k=0;k<j;k++) if(k!=r) {
                Word m=a[i]&a[j]&a[k];
                if(popcount(m)<4 || popcount(m&old)<3) continue;
                Word q=(1u<<i)|(1u<<j)|(1u<<k)|(1u<<r);
                terms[n++]={m,10+penalty[q]};
            }
            double heat=4.+6.*(1.-double(step)/period);
            auto noise=[&]{return -heat*log(-log(s.uniform()));};
            double low=noise();
            Word next=old;
            for(Word x=old;x;x&=x-1)
            for(Word y=262143^old;y;y&=y-1) {
                Word b=old^(x&-x)^(y&-y);
                int delta=0;
                for(int j=0;j<n;j++) {
                    auto [m,w]=terms[j];
                    delta+=w*(cost[popcount(b&m)]-cost[popcount(old&m)]);
                }
                double value=delta+noise();
                if(value<low) { low=value; next=b; }
            }
            for(int j=0;j<n;j++) {
                Word m=terms[j].mask;
                energy+=cost[popcount(next&m)]-cost[popcount(old&m)];
            }
            a[r]=next;
            if(energy<best) save(a,argv[5],best=energy);
            if(!best) break;
        }
        for(Word q:dirty) penalty[q]=0;
    }
    cout<<argv[1]<<" best "<<best<<" seconds "<<chrono::duration<double>(Clock::now()-t).count()<<endl;
}
