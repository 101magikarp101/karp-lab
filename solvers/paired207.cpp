// Classify pairs of disjoint 13-sets whose union is invariant under
// an involution. For u=116 also enumerate prefixes covering fixed points.
#include "cover65.hpp"
#include "paired_rows207.hpp"

namespace {
constexpr int u = 116;
Mask fixed;
std::vector<int> reps;
struct Partial { Mask a, forced; };
std::vector<Partial> choices;
long long prefixes, tested, valid, complete;

void prepare() {
    for (int x = 0; x < n; ++x) {
        if (u*x%n == x) fixed.set(x);
        if (u*x%n > x) reps.push_back(x);
    }
    for (auto [a,b] : special) {
        if ((a & fixed).count() != 4 || (b & fixed).count() != 4)
            throw std::runtime_error("unexpected fixed counts");
        for (int v : units) for (int t = 0; t < n; t += 9) {
            Pair p{transform(a,v,t), transform(b,v,t)};
            images.emplace(p.a | p.b, p);
        }
    }
    // The 13-set paired with the 12-set must meet at least two of
    // seven remaining fixed sites. Its closure uses at most nine pairs.
    for (const Row& a : bases) for (int h = 0; h < 9; ++h) {
        Mask m = row(a,1,h), f = m & fixed;
        Mask required = transform(m,u) & ~m;
        if (f.count() < 2 || (m | required | fixed).count() > 23+18) continue;
        for (int v : units) for (int t = 0; t < n; t += 9)
            choices.push_back({transform(m,v,t), transform(required,v,t)});
    }
    std::cerr << "images=" << images.size() << " choices=" << choices.size() << std::endl;
}

std::vector<Mask> ordinary;
std::unordered_set<Mask> tails;
long long candidates;
Cover65 cover;
Pair one, two;
Mask third;

void solve(const Mask& used, const Mask& short_row) {
    Mask taken = used | short_row;
    if (!tails.insert(taken).second) return;
    if (taken.count() != 77 || (taken & fixed) != fixed || transform(taken,u) != taken)
        throw std::logic_error("bad prefix");
    using U = std::uint64_t;
    U code[n]{};
    int i = 0, pivot = -1;
    for (int x : reps) if (!taken[x]) {
        if (pivot < 0) pivot = x;
        else code[x] = code[u*x%n] = U(1) << i++;
    }
    if (i != 64) throw std::logic_error("wrong orbit count");
    auto pack = [&](const Mask& m) {
        U bits = 0;
        for (auto x = m._Find_first(); x < n; x = m._Find_next(x))
            bits |= code[x];
        return bits;
    };
    auto first = [&](const Mask& m) { return m[pivot] || m[u*pivot%n]; };
    cover.first.clear();
    cover.pool.clear();
    for (auto& m : ordinary) if ((m & taken).none()) {
        (first(m) ? cover.first : cover.pool).push_back(pack(m));
        ++candidates;
    }
    if (!cover.solve()) return;

    std::string word(n, '.');
    auto paint = [&](const Mask& row, int j) {
        for (auto x = row._Find_first(); x < n; x = row._Find_next(x))
            word[x] = "0123456789ABCDEF"[j];
    };
    paint(one.a,0); paint(one.b,1); paint(two.a,2); paint(two.b,3);
    paint(third,4); paint(short_row,5);
    for (int j = 0; j < 5; ++j)
        for (auto& m : ordinary)
            if ((m & taken).none() && first(m) == (j == 0) && pack(m) == cover.answer[j]) {
                paint(m,6+2*j);
                paint(transform(m,u),7+2*j);
                break;
            }
    std::cout << "cyclic\t207\t16\t0\t" << word << std::endl;
    std::exit(0);
}

void fill(const Mask& used, Mask b, Mask diff, int start) {
    if (b.count() == 12) {
        ++complete;
        solve(used,b);
        return;
    }
    for (int i = start; i < int(reps.size()); ++i) {
        int x = reps[i];
        if (used[x] || b[x] || used[u*x%n] || b[u*x%n]) continue;
        Mask next = b, d = diff;
        if (add(next,d,x) && add(next,d,u*x%n)) fill(used,next,d,i+1);
    }
}

void short_pair(const Mask& occupied) {
    ++prefixes;
    for (auto& [a, forced] : choices) {
        if ((a & occupied).any()) continue;
        ++tested;
        Mask used = occupied | a;
        Mask required = forced | (fixed & ~used);
        Mask b, diff;
        bool ok = true;
        for (auto x = required._Find_first(); x < n; x = required._Find_next(x))
            if (!add(b,diff,x)) {
                ok = false;
                break;
            }
        if (!ok) continue;
        ++valid;
        third = a;
        fill(used,b,diff,0);
    }
}
}

int main() {
    Row a;
    while (std::cin >> a[0]) {
        for (int j = 1; j < 13; ++j)
            if (!(std::cin >> a[j])) throw std::invalid_argument("short row");
        if (a.front() != 0 || a.back() >= n || !std::is_sorted(a.begin(),a.end()))
            throw std::invalid_argument("bad base");
        bases.push_back(a);
    }
    if (bases.size() != 493) throw std::invalid_argument("expected full library");
    for (int i = 1; i < n; ++i) if (std::gcd(i,n) == 1) units.push_back(i);
    for (int v : {91,116,206}) classify(v);
    prepare();
    // One representative of each exchanged pair. Left multiplication
    // by u pairs the scales, interchanging the two projected classes.
    for (const Row& a : bases) for (int h = 0; h < 9; ++h) {
        Mask m = row(a,1,h);
        if ((m & transform(m,u)).any()) continue;
        for (int v : units) if (v < u*v%n)
            for (int t = 0; t < n; t += 9) ordinary.push_back(transform(m,v,t));
    }
    for (const auto& p : special) {
        one = p;
        Mask m = p.a | p.b;
        for (const auto& [s,q] : images) if ((s & m).none()) {
            two = q;
            short_pair(m | s);
        }
    }
    std::cerr << "ordinary=" << ordinary.size() << " tails=" << tails.size()
              << " candidates=" << candidates << " branches=" << cover.branches << '\n';
    std::cerr << "prefixes=" << prefixes << " tested=" << tested
              << " valid=" << valid << " complete=" << complete << '\n';
}
