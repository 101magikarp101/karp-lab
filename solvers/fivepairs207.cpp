// Complete a K-invariant region of 78 sites (three full pairs)
// or 77 sites (two full and one short). Use the original 207 sites.
#include "paired_rows207.hpp"
#include <fstream>
#include <set>

namespace {
using List = std::vector<Mask>;
List full, small, live[6];
Mask chosen[6];
std::set<std::string> regions;

void prepare(int u, bool need_short) {
    full.clear();
    small.clear();
    for (auto& base : bases) for (int h=0; h<n; ++h) {
        Mask a = row(base,1,h), b = transform(a,u);
        if ((a&b).any()) continue;
        for (int w : units) if (w<w*u%n) full.push_back(transform(a|b,w));
    }
    if (u==116) {
        classify(116);
        std::unordered_set<Mask> extra;
        for (const auto& [a,b] : special) for (int w : units)
            for (int h=0; h<n; h+=9) extra.insert(transform(a|b,w,h));
        full.insert(full.end(),extra.begin(),extra.end());
    }
    if (need_short) {
        int period=n/std::gcd(u-1,n);
        for (auto& m : short_pairs(u,period))
            for (int w : units) if (w<w*u%n)
                for (int h=0; h<n; h+=period) small.push_back(transform(m,w,h));
    }
    std::cerr<<"u="<<u<<" full="<<full.size()<<" short="<<small.size()<<std::endl;
}

bool cover(const Mask& remaining, int count) {
    auto x=remaining._Find_first();
    if (x>=n) throw std::logic_error("empty subproblem");
    for (auto& m : live[count]) if (m[x]) {
        chosen[count]=m;
        if (count==1) {
            if (m!=remaining) throw std::logic_error("bad final row");
            return true;
        }
        auto& next=live[count-1];
        next.clear();
        for (auto& r : live[count]) if ((m&r).none()) next.push_back(r);
        if (int(next.size())>=count-1 && cover(remaining^m,count-1)) return true;
    }
    return false;
}

void solve(const Mask& occupied, int u) {
    live[5].clear();
    for (auto& a : full) if ((occupied&a).none()) live[5].push_back(a);
    int prefixes=0;
    bool hit=false;
    if (occupied.count()==78) {
        for (auto& b : small) if ((occupied&b).none()) {
            ++prefixes;
            live[4].clear();
            for (auto& a : live[5]) if ((a&b).none()) live[4].push_back(a);
            if (cover(~(occupied|b),4)) {
                chosen[5]=b;
                hit=true;
                break;
            }
        }
    } else hit=cover(~occupied,5);
    std::cout<<u<<'\t'<<occupied<<'\t'<<live[5].size()<<'\t'<<prefixes<<'\n';
    if (hit) {
        for (int i=1; i<=5; ++i) std::cerr<<chosen[i]<<'\n';
        throw std::runtime_error("candidate completion");
    }
}
}

int main(int argc, char** argv) {
    if (argc<2) throw std::runtime_error("expected support tables");
    Row a;
    while (std::cin>>a[0]) {
        for (int i=1; i<13; ++i)
            if (!(std::cin>>a[i])) throw std::runtime_error("bad row");
        if (a[0]!=0 || a[12]>=207 || !std::is_sorted(a.begin(),a.end()))
            throw std::runtime_error("bad base");
        bases.push_back(a);
    }
    if (bases.size()!=493) throw std::runtime_error("expected full library");
    for (int i=1; i<n; ++i) if (std::gcd(i,n)==1) units.push_back(i);
    bool need_short=false;
    for (int i=1; i<argc; ++i) {
        std::ifstream input(argv[i]);
        if (!input) throw std::runtime_error("missing table");
        std::string s;
        while (input>>s) {
            Mask m(s);
            if (s.size()!=n || (m.count()!=77 && m.count()!=78) ||
                m!=transform(m,91) || m!=transform(m,116))
                throw std::runtime_error("bad region");
            if (m.count()==78) need_short=true;
            regions.insert(s);
        }
    }
    if (regions.empty()) throw std::runtime_error("no regions");
    for (int u : {91,116,206}) {
        prepare(u,need_short);
        for (auto& s : regions) solve(Mask(s),u);
    }
    std::cerr<<"checked "<<regions.size()<<" regions under all three multipliers\n";
}
