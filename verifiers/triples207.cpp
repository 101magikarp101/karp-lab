// Independent order-three tests. Work with disjoint lifted rows before
// forming the residual. Infer the third member of a multiplier triple
// by completing the moving orbits and adjoining fixed sites by DFS.
#include <array>
#include <bitset>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using Sites = std::bitset<207>;
using Columns = std::bitset<69>;
using Row = std::array<int,13>;
struct Entry { Columns one, two; int base, u, t; };
std::vector<Row> bases;
std::vector<Entry> table;
Columns moving;
Sites fixed;

Sites row(int i, int u, int t) {
    Sites m;
    for (int x : bases[i]) m.set((u*x+t)%207);
    return m;
}
Columns project(const Sites& a) {
    auto val = a | (a>>69) | (a>>138);
    Columns result;
    for (int i=0; i<69; ++i) result[i] = val[i];
    return result;
}
struct Ruler {
    Sites marks, distances;
    bool append(int x) {
        for (auto y=marks._Find_first(); y<207; y=marks._Find_next(y)) {
            int d = (207+x-y)%207;
            if (distances[d]) return false;
            distances.set(d).set(207-d);
        }
        marks.set(x);
        return true;
    }
    bool append(const Sites& s) {
        for (auto i=s._Find_first(); i<207; i=s._Find_next(i))
            if (!append(int(i))) return false;
        return true;
    }
};

void index_rows() {
    for (int x=0; x<207; x+=3) fixed.set(x);
    for (int x=0; x<69; ++x) if (x%3) moving.set(x);
    for (int i=0; i<int(bases.size()); ++i)
        for (int u=1; u<69; ++u) if (std::gcd(u,69)==1) {
            Columns one,two;
            for (int x : bases[i]) {
                int j = u*x%69;
                if (one[j]) two.set(j);
                one.flip(j);
            }
            for (int t=0; t<69; ++t) {
                table.push_back({one,two,i,u,t});
                one = (one<<1) | (one>>68);
                two = (two<<1) | (two>>68);
            }
        }
}
template<class F> void lift(const Entry& e, const Sites& a, F f) {
    for (int u=e.u; u<207; u+=69) {
        Sites b = row(e.base,u,e.t);
        for (int i=0; i<3; ++i) {
            if ((a&b).none()) f(b);
            b = (b<<69) | (b>>138);
        }
    }
}

void translation() {
    int disjoint = 0;
    for (int i=0; i<int(bases.size()); ++i) {
        auto a = row(i,1,0);
        auto p = project(a);
        std::vector<std::pair<Columns,Sites>> near;
        for (auto& e : table) {
            Columns cols = p | e.one | e.two;
            if (cols.count()>17) continue;
            lift(e,a,[&](Sites b) {
                for (auto& [q,c] : near) {
                    if ((b&c).any() || (q|cols).count()!=17) continue;
                    ++disjoint;
                    Sites s = a|b|c;
                    Sites fill = ((s<<69)|(s>>138)|(s<<138)|(s>>69)) & ~s;
                    if (fill.count()!=12 || Ruler{}.append(fill))
                        throw std::runtime_error("unexpected complement");
                }
                near.emplace_back(cols,b);
            });
        }
    }
    std::cout << "disjoint=" << disjoint << " short=0" << std::endl;
}

int total;
void complete(const Sites& a, const Sites& used, Ruler c, int begin) {
    if (c.marks.count()==13) {
        if (((a<<69)|(a>>138))!=c.marks && ((a<<138)|(a>>69))!=c.marks)
            throw std::runtime_error("third row is not a translate");
        if ((used|c.marks)!= (a | (a<<69) | (a>>138) | (a<<138) | (a>>69)))
            throw std::runtime_error("union is not a development");
        ++total;
        return;
    }
    for (int x=begin; x<207; x+=3) if (!used[x]) {
        Ruler next=c;
        if (next.append(x)) complete(a,used,next,x+3);
    }
}
void multiplier() {
    for (int i=0; i<int(bases.size()); ++i) for (int h=0; h<3; ++h) {
        auto a = row(i,1,h);
        auto p = project(a) & moving;
        Columns one;
        for (int x : bases[i]) one.flip((x+h)%69);
        one &= moving;
        for (const Entry& e : table) {
            // A column containing only one site of A union B forces two
            // sites in C. Such columns cannot occur twice.
            Columns lonely = (one & ~(e.one|e.two)) | (moving & e.one & ~p);
            if (lonely.count()>1) continue;
            lift(e,a,[&](Sites b) {
                if ((b&fixed).count()<(a&fixed).count()) return;
                Sites used=a|b;
                Sites fill=((used<<69)|(used>>138)|(used<<138)|(used>>69)) & ~(used|fixed);
                if (fill.count()+(b&fixed).count()>13) return;
                Ruler c;
                if (c.append(fill)) complete(a,used,c,0);
            });
        }
    }
    std::cout << "triples=" << total << " all translates" << std::endl;
}
}

int main() {
    Row r;
    while (std::cin >> r[0]) {
        for (int i=1; i<13; ++i)
            if (!(std::cin >> r[i])) throw std::runtime_error("short base");
        Ruler check;
        for (int x : r) if (x<0 || x>=207 || !check.append(x))
            throw std::runtime_error("bad base");
        bases.push_back(r);
    }
    if (bases.size()!=493) throw std::runtime_error("expected full library");
    index_rows();
    translation();
    multiplier();
}
