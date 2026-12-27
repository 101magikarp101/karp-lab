// Two pairs invariant under u whose combined support is invariant
// under the Klein four-group. Report all possible re-pairings up to units.
#include "paired_rows207.hpp"
#include "cover65.hpp"

namespace {
std::map<std::string,int> types;

void record(const Mask& m, int u) {
    std::string key;
    for (int x : units) {
        auto t = transform(m,x).to_string();
        if (key.empty() || key > t) key = t;
    }
    types[key] |= u==91 ? 1 : u==116 ? 2 : 4;
}

// An odd invariant set contains the unique singleton orbit, zero.
void short_region() {
    int count=0;
    for (const Row& a : bases) for (int h=0; h<n; ++h) {
        Mask m = row(a,1,h);
        Mask closure = m | transform(m,91) | transform(m,116) | transform(m,206);
        closure.set(0);
        if (closure.count()>25) continue;
        if (closure.count()<25) throw std::runtime_error("spare places");
        ++count;
        Mask b, diff;
        for (int x=0; x<n; ++x)
            if (closure[x] && !m[x] && !add(b,diff,x)) break;
        if (b.count()==12) throw std::runtime_error("single short pair");
    }
    std::cerr << "25-site closures=" << count << '\n';
}

// The short pair is the second union in this search. A full set
// forces the missing mates. Any residual space is filled by whole
// orbits, now also permitting fixed sites.
void extend(int u, const Mask& a, Mask b, Mask diff, int start,
            std::unordered_set<Mask>& out) {
    if (b.count()==12) {
        out.insert(a|b);
        return;
    }
    for (int x=start; x<n; ++x) {
        int y=u*x%n;
        if (x>y || a[x] || a[y] || b[x] || b[y]) continue;
        if (x<y && b.count()==11) continue;
        Mask next=b, d=diff;
        if (add(next,d,x) && (x==y || add(next,d,y)))
            extend(u,a,next,d,x+1,out);
    }
}

std::unordered_set<Mask> short_pairs(int u, int period) {
    std::unordered_set<Mask> out;
    for (const auto& base : bases) for (int t=0; t<period; ++t) {
        Mask a = row(base,1,t);
        Mask forced = transform(a,u) & ~a;
        if (forced.count()>12) continue;
        Mask b,diff;
        for (auto x=forced._Find_first(); x<n; x=forced._Find_next(x))
            if (!add(b,diff,x)) throw std::runtime_error("bad required set");
        extend(u,a,b,diff,0,out);
    }
    return out;
}

void mixed(int u, bool short_pair) {
    // u and v generate all four multipliers. Normalize just the first
    // union by scaling, since translating can move the common centre.
    int v = u == 206 ? 91 : 206;
    std::unordered_map<Mask,std::vector<Mask>> keys;
    auto insert = [&](Mask m) {
        Mask d = m ^ transform(m,v);
        if (d.none()) throw std::runtime_error("invariant single pair");
        keys[d].push_back(m);
    };
    for (auto& base : bases) for (int h=0; h<n; ++h) {
        Mask a = row(base,1,h), b = transform(a,u);
        if ((a&b).none()) insert(a|b);
    }
    if (u == 116) for (auto [a,b] : special) for (int t=0; t<n; t+=9)
        insert(transform(a|b,1,t));

    // Disjoint sets have invariant union iff their symmetric
    // differences with their respective v-images agree.
    auto check = [&](Mask a) {
        auto it = keys.find(a ^ transform(a,v));
        if (it == keys.end()) return;
        for (const Mask& b : it->second) if ((a&b).none()) record(a|b,u);
    };
    if (short_pair) {
        int period=n/std::gcd(n,u-1);
        auto list=short_pairs(u,period);
        for (auto& pair : list) for (int w : units) if (w < w*u%n)
            for (int h=0; h<n; h+=period) check(transform(pair,w,h));
        std::cerr << "normalized short pairs=" << list.size() << '\n';
    } else {
        for (auto& base : bases) for (int h=0; h<n; ++h) {
            Mask a = row(base,1,h), b = transform(a,u);
            if ((a&b).any()) continue;
            for (int w : units) if (w < w*u%n) check(transform(a|b,w));
        }
        if (u==116) for (const auto& p : images) check(p.first);
    }
    std::cerr << "u=" << u << " distinct keys=" << keys.size() << '\n';
}

// With the exceptional full pairs placed, force all remaining fixed
// sites into the final pair. Fill any spare places by whole two-orbits.
bool fill(int u, const Mask& used, Mask b, Mask diff, int start) {
    if (b.count()==12) return true;
    for (int x=start; x<n; ++x) {
        int y = x*u%n;
        if (x>=y || used[x] || used[y] || b[x] || b[y]) continue;
        Mask next=b, d=diff;
        if (add(next,d,x) && add(next,d,y) && fill(u,used,next,d,x+1))
            return true;
    }
    return false;
}

void exclude(const Mask& core, int u) {
    Mask fixed;
    for (int x=0; x<n; ++x) if (x*u%n==x) fixed.set(x);
    int need = (fixed & ~core).count();
    int cap = u==91 ? 3 : 5;
    std::vector<Mask> options;
    if (u==116) for (const auto& p : images)
        if ((p.first&core).none()) options.push_back(p.first);

    std::vector<Mask> prefixes;
    if (need <= 2*cap) prefixes.push_back(core);
    if (u==116 && need>=8 && need-8<=2*cap)
        for (auto a : options) prefixes.push_back(core|a);
    if (u==116 && need>=16)
        for (auto a : options) for (auto b : options)
            if ((a&b).none()) prefixes.push_back(core|a|b);
    std::cerr << "complement u=" << u << " fixed=" << need
              << " prefixes=" << prefixes.size() << '\n';
    if (prefixes.empty()) return;

    for (auto& base : bases) for (int w : units) for (int h=0; h<n; ++h) {
        Mask a = row(base,w,h);
        if ((a&core).any()) continue;
        Mask forced = transform(a,u) & ~a;
        if (forced.count()>12) continue;
        for (auto used : prefixes) {
            if ((used&a).any()) continue;
            used |= a;
            Mask required = forced | (fixed & ~used);
            if (required.count()>12) continue;
            Mask b, diff;
            for (auto x=required._Find_first(); x<n; x=required._Find_next(x))
                if (!add(b,diff,x)) break;
            if (b==required && fill(u,used,b,diff,0))
                throw std::runtime_error("possible short pair");
        }
    }
}
// A remaining reflection-invariant complement has 78 free sites.
// Distinguish one and use the five-row solver on each 65-site tail.
void six(const Mask& core) {
    using Small = std::uint64_t;
    using Bits = __uint128_t;
    auto site = [](int x) { return Bits(1)<<std::min(x,n-x); };
    Bits free=0;
    for (int x=1;x<=103;++x) if (!core[x]) free|=site(x);
    Bits bit = free&-free;
    std::vector<Bits> pivot, other;
    for (int w : units) if (w<=103)
        for (auto& a : bases) for (int h=0; h<n; ++h) {
            Bits m=0;
            for (int x : a) {
                Bits q=site((x*w+h)%n);
                if (!(q&free) || (q&m)) {
                    m=0;
                    break;
                }
                m |= q;
            }
            if (m) (m&bit ? pivot : other).push_back(m);
        }
    std::cerr<<"pivot="<<pivot.size()<<" others="<<other.size()<<std::endl;
    Cover65 cover;
    cover.rare=true;
    long long total=0;
    for (Bits m : pivot) {
        Bits left=free^m, next=left&-left;
        left^=next;
        Small code[104]{};
        int pos=0;
        for (int x=1; x<=103; ++x) if (left&site(x)) code[x]=Small(1)<<pos++;
        if (pos!=64) throw std::logic_error("bad count");
        cover.first.clear();
        cover.pool.clear();
        for (Bits a : other) if (!(a&m)) {
            Small r=0;
            for (int k : {0,64}) for (Small b=a>>k;b;b&=b-1) r|=code[k+std::countr_zero(b)];
            (a&next?cover.first:cover.pool).push_back(r);
            ++total;
        }
        if (cover.solve()) throw std::runtime_error("possible cover");
    }
    std::cerr<<"rows="<<total<<" branches="<<cover.branches<<" hits="<<cover.union_hits<<std::endl;
}

}

int main(int argc, char** argv) {
    bool short_pair = argc==2 && std::string(argv[1])=="--short";
    if (argc!=1 && !short_pair) throw std::runtime_error("usage: mixed207 [--short]");
    Row a;
    while (std::cin >> a[0]) {
        for (int j=1; j<13; ++j)
            if (!(std::cin >> a[j])) throw std::runtime_error("bad base");
        if (a.front()!=0 || a.back()>=n || !std::is_sorted(a.begin(),a.end()))
            throw std::runtime_error("bad marks");
        bases.push_back(a);
    }
    if (bases.size()!=493) throw std::runtime_error("expected full library");
    for (int i=1; i<n; ++i) if (std::gcd(i,n)==1) units.push_back(i);
    for (int u : {91,116,206}) classify(u);
    for (auto [x,y] : special) for (int w : units) for (int h=0; h<n; h+=9)
        images.emplace(transform(x|y,w,h),Pair{});
    short_region();
    for (int u : {91,116,206}) mixed(u,short_pair);
    for (const auto& [s,t] : types) {
        std::cout << t << '\t' << s << '\n';
        if (t==7) continue;
        if (short_pair) {
            Mask core(s);
            int f9=0, f23=0;
            for (int x=0; x<n; ++x) if (!core[x]) {
                f9 += x%23==0;
                f23 += x%9==0;
            }
            if (!(t&1) && !f9) throw std::runtime_error("possible 91 case");
            if (!(t&2) && f23%8==0) throw std::runtime_error("possible 116 case");
            if (!(t&4)) six(core);
            continue;
        }
        if (t!=4) throw std::runtime_error("unexpected type");
        for (int u : {91,116}) exclude(Mask(s),u);
    }
    std::cerr << types.size() << " supports, no exceptional completion\n";
}
