// Independent verifier for five-pair completions of K-invariant 78-site and
// 77-site regions at order 207. Generates exceptional and short pairs by
// unordered sums (via verifiers/paired_rows207.hpp) and covers complements
// using minimum-remaining-values (MRV) site pivoting, union pruning, and
// hash lookup for the final pair.
#include "paired_rows207.hpp"
#include <fstream>
#include <set>
#include <string>

namespace {
List full_rows, short_rows;
std::set<std::string> regions;

Set scale_shift(const Set& s, int w, int t = 0) {
    Set out;
    for (auto x = s._Find_first(); x < n; x = s._Find_next(x))
        out.set((int(x) * w + t) % n);
    return out;
}

void prepare(int v, bool need_short) {
    init(v);
    special.clear();
    full_rows.clear();
    short_rows.clear();
    std::vector<int> units;
    for (int i = 1; i < n; ++i)
        if (std::gcd(i, n) == 1) units.push_back(i);

    for (const Row& r : library) {
        for (int h = 0; h < n; ++h) {
            Set a = translate(r, h);
            Set b = scale_shift(a, u);
            if ((a & b).any()) continue;
            Set ab = a | b;
            for (int w : units)
                if (w < w * u % n) full_rows.push_back(scale_shift(ab, w));
        }
    }
    if (u == 116) {
        full_pairs();
        for (const Set& s : special) full_rows.push_back(s);
    }

    if (need_short) {
        int period = n / int(fixed.count());
        Family norm_short;
        for (const Row& r : library) {
            for (int h = 0; h < period; ++h) {
                Set a = translate(r, h);
                Set req = missing(a);
                if (req.count() > 12) continue;
                Candidate b;
                if (!b.insert(req)) throw std::logic_error("bad required orbit");
                List partners;
                pad(a | req, b, 12 - int(req.count()), 0, partners);
                for (const Set& p : partners) norm_short.insert(a | p);
            }
        }
        Family all_short;
        for (const Set& m : norm_short) {
            for (int w : units) if (w < w * u % n) {
                for (int h = 0; h < n; h += period) {
                    Set img = scale_shift(m, w, h);
                    if (all_short.insert(img).second) short_rows.push_back(img);
                }
            }
        }
    }
    std::cerr << "u=" << u << " full=" << full_rows.size()
              << " short=" << short_rows.size() << '\n';
}

bool cover_mrv(const Set& remaining, const List& cands, const Family& lookup,
               int left, List& chosen) {
    if (left == 1) {
        if (!lookup.contains(remaining)) return false;
        chosen.push_back(remaining);
        return true;
    }
    if (int(cands.size()) < left) return false;
    Set cover_union;
    int freq[n]{};
    for (const Set& r : cands) {
        cover_union |= r;
        for (auto x = r._Find_first(); x < n; x = r._Find_next(x)) ++freq[x];
    }
    if ((cover_union & remaining) != remaining) return false;

    int pivot = -1, best = int(cands.size()) + 1;
    for (auto x = remaining._Find_first(); x < n; x = remaining._Find_next(x)) {
        if (freq[x] < best) {
            best = freq[x];
            pivot = int(x);
            if (best <= 1) break;
        }
    }
    if (best == 0) return false;

    List next;
    next.reserve(cands.size());
    for (const Set& m : cands) {
        if (!m[pivot]) continue;
        next.clear();
        for (const Set& r : cands)
            if ((r & m).none()) next.push_back(r);
        if (int(next.size()) < left - 1) continue;
        chosen.push_back(m);
        if (cover_mrv(remaining ^ m, next, lookup, left - 1, chosen)) return true;
        chosen.pop_back();
    }
    return false;
}

void verify_region(const Set& occupied) {
    List avail;
    Family lookup;
    for (const Set& r : full_rows) {
        if ((occupied & r).none()) {
            avail.push_back(r);
            lookup.insert(r);
        }
    }
    int prefixes = 0;
    bool hit = false;
    List chosen;
    if (occupied.count() == 78) {
        List sub;
        sub.reserve(avail.size());
        for (const Set& s : short_rows) {
            if ((occupied & s).any()) continue;
            ++prefixes;
            sub.clear();
            for (const Set& r : avail)
                if ((r & s).none()) sub.push_back(r);
            chosen.clear();
            if (cover_mrv(~(occupied | s), sub, lookup, 4, chosen)) {
                chosen.push_back(s);
                hit = true;
                break;
            }
        }
    } else {
        hit = cover_mrv(~occupied, avail, lookup, 5, chosen);
    }
    std::cout << u << '\t' << occupied << '\t' << avail.size() << '\t' << prefixes << '\n';
    if (hit) {
        for (const Set& m : chosen) std::cerr << m << '\n';
        throw std::runtime_error("found five-pair completion");
    }
}
} // namespace

int main(int argc, char** argv) {
    if (argc < 2) throw std::runtime_error("expected region table files");
    Row r;
    while (std::cin >> r[0]) {
        for (int i = 1; i < 13; ++i)
            if (!(std::cin >> r[i])) throw std::runtime_error("short base");
        Candidate c;
        for (int x : r)
            if (x < 0 || x >= n || c.marks[x] || !c.insert(x))
                throw std::runtime_error("non-Sidon base");
        library.push_back(r);
    }
    if (library.size() != 493) throw std::runtime_error("expected full library");

    bool need_short = false;
    for (int i = 1; i < argc; ++i) {
        std::ifstream in(argv[i]);
        if (!in) throw std::runtime_error("missing region file");
        std::string s;
        while (in >> s) {
            Set m(s);
            if (s.size() != n || (m.count() != 77 && m.count() != 78) ||
                m != scale_shift(m, 91) || m != scale_shift(m, 116))
                throw std::runtime_error("invalid K-invariant region");
            if (m.count() == 78) need_short = true;
            regions.insert(s);
        }
    }
    if (regions.empty()) throw std::runtime_error("no regions");

    for (int v : {91, 116, 206}) {
        prepare(v, need_short);
        for (const std::string& s : regions) verify_region(Set(s));
    }
    std::cerr << "PASS checked " << regions.size()
              << " regions under all three multipliers\n";
}
