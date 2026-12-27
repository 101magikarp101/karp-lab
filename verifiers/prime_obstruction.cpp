// Exhaustive decision: can p prime support a modular Sidon set of r marks?
// The value of e is the minimum third mark under ALL affine renamings
// of the set that take a pair to 0,1. See docs/obstruction.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int MAX = 192;
using U = std::uint64_t;
struct Mask {
    U word[3]{};
    void add(int i) { word[i/64] |= U(1) << (i%64); }
    bool test(int i) const { return word[i/64] >> (i%64) & 1; }
    Mask& operator|=(const Mask &other) {
        for (int i=0;i<3;++i) word[i] |= other.word[i];
        return *this;
    }
    Mask without(const Mask &other) const {
        return {{word[0]&~other.word[0], word[1]&~other.word[1], word[2]&~other.word[2]}};
    }
    int size() const {
        return std::popcount(word[0])+std::popcount(word[1])+std::popcount(word[2]);
    }
    int pop() {
        int i=word[0] ? 0 : (word[1] ? 1 : 2);
        int x=64*i+std::countr_zero(word[i]);
        word[i] &= word[i]-1;
        return x;
    }
};
struct Periodic {
    // Two copies, with zero padding. Only the first p output bits are used.
    U a[7]{};
    void add(int i, int p) {
        a[i/64] |= U(1)<<(i%64);
        i+=p;
        a[i/64] |= U(1)<<(i%64);
    }
    Mask from(int x) const {
        Mask r;
        int i=x/64;
        for (int j=0;j<3;++j) {
            r.word[j]=a[i+j]>>(x%64);
            if(x%64) r.word[j]|=a[i+j+1]<<(64-x%64);
        }
        return r;
    }
};
struct Search {
    int p,goal;
    int marks[MAX]{};
    Mask forbid[MAX][MAX]{};
    U nodes[MAX]{};
    // Each candidate y could join X by itself. Adding x additionally excludes
    // three-point collisions, and all y in (X+X)-x or x+(X-X).
    bool visit(int r, Mask options, const Periodic &sum, const Periodic &diff) {
        ++nodes[r];
        int count=options.size();
        while (count-- >= goal-r) {
            int x=options.pop();
            marks[r]=x;
            if (r+1==goal) return true;
            Mask bad=sum.from(x);
            bad |= diff.from(p-x);
            const auto &line=forbid[x];
            for(int a=0;a<r;++a) bad|=line[marks[a]];
            Mask next=options.without(bad);
            if (next.size()<goal-r-1) continue;
            Periodic s=sum, d=diff;
            for(int a=0;a<r;++a) {
                int y=marks[a];
                s.add((x+y)%p,p);
                d.add(x-y,p);
                d.add(p-(x-y),p);
            }
            if (visit(r+1,next,s,d)) return true;
        }
        return false;
    }
    bool run(int e) {
        // The orbit of 2 (an arithmetic progression), plus all orbits
        // ruled out by the choice of the least third entry.
        std::vector<int> bad;
        for(int z=2;z<p;++z) {
            int t[3]={0,1,z};
            bool smaller=false;
            for(int i=0;i<3;++i) for(int j=0;j<3;++j) if(i!=j) {
                for(int b=2;b<e;++b)
                    if ((t[i]+(t[j]-t[i])*b-t[3-i-j])%p==0) smaller=true;
            }
            if (smaller) bad.push_back(z);
        }
        if (std::find(bad.begin(),bad.end(),e)!=bad.end()) return false;
        for(int i=0;i<p;++i) for(int j=0;j<p;++j) {
            Mask m;
            for(int z:bad) m.add((i+(j-i)*z+p*p)%p);
            forbid[i][j]=m;
        }
        marks[0]=0;marks[1]=1;marks[2]=e;
        if(goal==3) return true;
        Mask options;
        // Check the entire initial candidate set directly.
        for(int x=e+1;x<p;++x) {
            if (forbid[0][1].test(x) || forbid[0][e].test(x) || forbid[1][e].test(x)) continue;
            if (x==e+1 || (x+e)%p==1) continue; // x+0=e+1 or x+e=0+1
            // x+1=e+0 is impossible for x>e.
            options.add(x);
        }
        Periodic s,d;
        for(int i=0;i<3;++i) for(int j=0;j<i;++j) {
            s.add((marks[i]+marks[j])%p,p);
            d.add(marks[i]-marks[j],p);
            d.add(p-(marks[i]-marks[j]),p);
        }
        return visit(3,options,s,d);
    }
};
Search solver;
}
int main(int argc,char **argv) try {
    if (argc!=3 && argc!=4) throw std::runtime_error("prime_obstruction p marks [one-third]");
    int p=std::stoi(argv[1]), goal=std::stoi(argv[2]);
    if (p<5 || p>MAX || goal<3 || goal>=MAX) throw std::runtime_error("outside supported range");
    for(int x=2;x*x<=p;++x) if(p%x==0) throw std::runtime_error("p must be prime");
    solver.p=p;solver.goal=goal;
    int first=3, last=(p+1)/2;
    if(argc==4) {
        first=last=std::stoi(argv[3]);
        if(first<3 || first>(p+1)/2) throw std::runtime_error("bad third");
    }
    bool found=false;
    for(int e=first;e<=last;++e) {
        std::fill_n(solver.nodes,MAX,0);
        found=solver.run(e);
        if (!solver.nodes[3] && !found) continue;
        std::cout<<"{\"p\":"<<p<<",\"goal\":"<<goal<<",\"third\":"<<e<<",\"nodes\":[";
        for(int h=3;h<goal;++h) std::cout<<(h==3?"":",")<<solver.nodes[h];
        std::cout<<"],\"cpu_s\":"<<double(std::clock())/CLOCKS_PER_SEC<<"}\n"<<std::flush;
        if(found) break;
    }
    std::cout<<"{\"p\":"<<p<<",\"goal\":"<<goal<<",\"full_domain\":"<<(argc==3?"true":"false")
             <<",\"result\":\""<<(found?"exists":"empty")<<"\",\"witness\":[";
    if(found) for(int i=0;i<goal;++i) std::cout<<(i?",":"")<<solver.marks[i];
    std::cout<<"]}\n";
} catch(const std::exception &e) {
    std::cerr<<e.what()<<"\n";return 1;
}
