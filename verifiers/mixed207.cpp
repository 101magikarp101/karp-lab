// Enumerate the two halves of each Klein four-group orbit. Generate
// every pair at its actual location and match by incomplete orbits.
#include "paired_rows207.hpp"
#include <bit>
#include <cstdint>
#include <fstream>
#include <map>

namespace {
using U = std::uint64_t;
std::map<std::string,int> result;
int which[n];
List cells;

void partition() {
    Set seen;
    for (int i=0; i<n; ++i) if (!seen[i]) {
        Set group;
        for (int s : {1,91,116,206}) {
            int x = s*i%n;
            group.set(x);
            which[x] = cells.size();
        }
        cells.push_back(group);
        seen |= group;
    }
    if (cells.size()!=60) throw std::runtime_error("orbit count");
}

struct Parts {
    U left=0, right=0;
    U partial() const { return left ^ right; }
};

void collect(int flag) {
    // A cell comprises one or two orbits under u. For one orbit,
    // occupancy sets both flags. For two, use one flag per orbit.
    U left[n]{}, right[n]{};
    for (int i=0; i<60; ++i) {
        int x = cells[i]._Find_first();
        Set first;
        first.set(x).set(u*x%n);
        for (int y=0; y<n; ++y) if (cells[i][y]) {
            if (first[y]) left[y] = U(1)<<i;
            if (!first[y] || first==cells[i]) right[y] = U(1)<<i;
        }
    }
    std::vector<Parts> rows;
    auto append = [&](Set both) {
        Parts p;
        for (auto x=both._Find_first(); x<n; x=both._Find_next(x)) {
            p.left |= left[x];
            p.right |= right[x];
        }
        if (!p.partial()) throw std::runtime_error("single full pair");
        rows.push_back(p);
    };
    if (u==116) for (const auto& s : special) append(s);
    for (auto& base : library)
        for (int k=1; k<n; ++k) if (std::gcd(k,n)==1 && k<u*k%n)
            for (int h=0; h<n; ++h) {
                Set both;
                for (int x : base) {
                    int y = (k*x+h)%n;
                    both.set(y).set(u*y%n);
                }
                if (both.count()==26) append(both);
            }
    std::sort(rows.begin(),rows.end(),[](auto a,auto b){return a.partial()<b.partial();});
    std::unordered_set<U> supports;
    for (std::size_t i=0; i<rows.size(); ++i) {
        Parts a=rows[i];
        for (std::size_t j=i+1; j<rows.size() && rows[j].partial()==a.partial(); ++j) {
            Parts b=rows[j];
            if ((a.left&b.left) || (a.right&b.right)) continue;
            supports.insert(a.left|b.left);
        }
    }
    std::cerr << "u=" << u << " pairs=" << rows.size() << " supports=" << supports.size() << '\n';
    while (!supports.empty()) {
        U z = *supports.begin();
        std::string key;
        for (int k=1; k<n; ++k) if (std::gcd(k,n)==1) {
            U scaled = 0;
            Set image;
            for (U m=z; m; m&=m-1) {
                auto x = cells[std::countr_zero(m)]._Find_first();
                int i = which[x*k%n];
                scaled |= U(1)<<i;
                image |= cells[i];
            }
            if (image.count()!=52) throw std::runtime_error("unexpected size");
            supports.erase(scaled);
            std::string s=image.to_string();
            if (key.empty() || s<key) key=s;
        }
        result[key] |= flag;
    }
}

// Choose the full member of the short pair first, then place
// exceptional unions until the remaining fixed points fit.
long long attempts;
void place(const Set& used, const Set& forced, const List& exceptional, int start) {
    Set required = forced | (fixed & ~used);
    if (required.count()<=12) {
        ++attempts;
        Candidate b;
        if (b.insert(required)) {
            List out;
            pad(used|required,b,12-int(required.count()),0,out);
            if (!out.empty()) throw std::runtime_error("short pair possible");
        }
    }
    if ((fixed & ~used).count()<8) return;
    for (int i=start; i<int(exceptional.size()); ++i) {
        const auto& m = exceptional[i];
        if ((used&m).none()) place(used|m,forced,exceptional,i+1);
    }
}

void check_complement(Set region) {
    List exceptional;
    if (u==116) for (auto& s : special) if ((s&region).none()) exceptional.push_back(s);
    attempts=0;
    for (auto& base : library) for (int h=0; h<n; ++h) {
        Set a=translate(base,h), b=missing(a);
        if (b.count()>12) continue;
        for (int k=1; k<n; ++k) if (std::gcd(k,n)==1) {
            Set full;
            for (int x : base) full.set((x+h)*k%n);
            if ((full&region).any()) continue;
            Set forced;
            for (auto x=b._Find_first(); x<n; x=b._Find_next(x)) forced.set(x*k%n);
            place(region|full,forced,exceptional,0);
        }
    }
    std::cerr << "u=" << u << " required sets tested=" << attempts << '\n';
}
}

int main(int argc, char** argv) {
    if (argc!=2) throw std::runtime_error("expected primary table path");
    Row r;
    while (std::cin >> r[0]) {
        for (int i=1; i<13; ++i)
            if (!(std::cin >> r[i])) throw std::runtime_error("bad row");
        Candidate c;
        for (int x : r) if (x<0 || x>=n || c.marks[x] || !c.insert(x))
            throw std::runtime_error("bad input");
        library.push_back(r);
    }
    if (library.size()!=493) throw std::runtime_error("expected full library");
    partition();
    int small=0;
    for (auto& r : library) for (int t=0; t<n; ++t) {
        Set a=translate(r,t), hull=cells[0];
        for (const auto& cell : cells) if ((cell&a).any()) hull |= cell;
        if (hull.count()>25) continue;
        ++small;
        Candidate b;
        if (hull.count()!=25 || b.insert(hull & ~a))
            throw std::runtime_error("possible short pair");
    }
    std::cerr << "25-site closures=" << small << '\n';
    int flag=1;
    for (int v : {91,116,206}) {
        init(v);
        full_pairs();
        collect(flag);
        flag *= 2;
    }
    std::ifstream table(argv[1]);
    std::string key;
    int type;
    for (auto& [s,t] : result) {
        if (!(table>>type>>key) || s!=key || t!=type)
            throw std::runtime_error("table mismatch");
        if (t==7) continue;
        if (t!=4) throw std::runtime_error("unknown type");
        for (int v : {91,116}) {
            init(v);
            check_complement(Set(s));
        }
    }
    if (result.empty() || table>>key) throw std::runtime_error("bad table length");
    std::cout << "PASS " << result.size() << " regions, no exceptional completion\n";
}
