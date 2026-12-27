// Bounded construction search at 207. Failure of a sample says nothing
// about the existence of a partition. Input is the 13-mark affine library.
#include "cover65.hpp"
#include <algorithm>
#ifdef __BMI2__
#include <immintrin.h>
#endif
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
constexpr int n = 207;
using Mask = __uint128_t;
using Small = std::uint64_t;
using Row = std::array<int, 13>;
struct Lift { int base, scale, offset; };

std::vector<Row> bases;
std::vector<Mask> masks;
std::vector<Lift> lifts;
std::vector<std::string> short_centres;
std::string word;
std::mt19937_64 rng;
Small branches = 0, lookups = 0;
constexpr char colours[] = "0123456789ABCDEF";

Mask site(int x) {
    return Mask(1) << std::min(x, n - x);
}

void read() {
    for (std::string line; std::getline(std::cin, line);) {
        std::istringstream in(line);
        Row row;
        for (int& x : row)
            if (!(in >> x) || x < 0 || x >= n) throw std::runtime_error("bad library row");
        std::string extra;
        if (in >> extra) throw std::runtime_error("extra field");
        bool seen[n]{};
        for (int a : row) for (int b : row) {
            if (a == b) continue;
            int d = (a + n - b) % n;
            if (seen[d]) throw std::runtime_error("repeated directed difference");
            seen[d] = true;
        }
        if (!std::is_sorted(row.begin(), row.end()) ||
            std::adjacent_find(row.begin(), row.end()) != row.end())
            throw std::runtime_error("expected increasing marks");
        bases.push_back(row);
    }
    // Negation leaves projected supports unchanged.
    for (int u = 1; u <= n / 2; ++u) {
        if (std::gcd(u, n) != 1) continue;
        for (int i = 0; i < int(bases.size()); ++i) {
            for (int h = 0; h < n; ++h) {
                Mask mask = 0;
                for (int a : bases[i]) {
                    int x = (u * a + h) % n;
                    if (!x || (mask & site(x))) {
                        mask = 0;
                        break;
                    }
                    mask |= site(x);
                }
                if (mask) {
                    masks.push_back(mask);
                    lifts.push_back({i, u, h});
                }
            }
        }
    }
    if (masks.empty()) throw std::runtime_error("no eligible rows");
}

Mask put(Lift p, int i) {
    Mask used = 0;
    for (int a : bases[p.base]) {
        int x = (p.scale * a + p.offset) % n;
        if (word[x] != '.' || (x && word[n - x] != '.'))
            throw std::runtime_error("overlap in lifted solution");
        word[x] = colours[2 * i];
        if (x) word[n - x] = colours[2 * i + 1];
        used |= site(x);
    }
    return used;
}

// An opposite pair in the full row leaves zero and eleven reflected
// singletons for the short row. Check the latter by directed differences.
void find_centres() {
    for (auto& base : bases)
        for (int x : base) for (int y : base) if (x < y) {
            int c = (x + y) * 104 % n;
            std::string core(n, '.');
            core[0] = '1';
            std::vector<int> other = {0};
            for (int z : base) {
                int a = (z + n - c) % n;
                core[a] = '0';
                if (z == x || z == y) continue;
                core[n-a] = '1';
                other.push_back(n-a);
            }
            bool seen[n]{};
            bool valid = true;
            for (int a : other) for (int b : other) if (a != b) {
                int d = (a + n - b) % n;
                if (seen[d]) valid = false;
                seen[d] = true;
            }
            if (valid) short_centres.push_back(core);
        }
    if (short_centres.empty()) throw std::runtime_error("no short centres");
}

// Pick the row containing 0 and two more disjoint rows. The first row's
// reflected class has just 12 marks. The remaining 65 sites are free pairs.
Mask sample(int pairs = 3) {
    Mask used = 0;
    if (short_centres.empty()) {
        word.assign(n, '.');
        int b = int(rng() % bases.size());
        used = put({b, 1, n - bases[b][rng() % 13]}, 0);
    } else {
        word = short_centres[rng() % short_centres.size()];
        for (int i = 0; i < n; ++i)
            if (word[i] != '.') used |= site(i);
    }
    for (int i = 1; i < pairs; ++i) {
        int tries = 0;
        std::size_t j;
        do {
            if (++tries > 100000) throw std::runtime_error("could not sample a disjoint row");
            j = rng() % masks.size();
        } while (masks[j] & used);
        used |= put(lifts[j], i);
    }
    return used;
}

// Separate the rows touching one distinguished pair. The other 64
// coordinates can then be packed into one machine word.
struct Tail {
    std::array<Small, 104> code{};
    std::vector<Small> first, pool, second, third;
    std::unordered_set<Small> last;
    std::vector<int> live;
    Mask pivot;

    Small pack(Mask mask) const {
        Small out = 0;
        for (int i : {0, 64}) {
            Small part = Small(mask >> i);
            for (; part; part &= part - 1)
                out |= code[i + std::countr_zero(part)];
        }
        return out;
    }

    void prepare(Mask used) {
        first.clear();
        pool.clear();
        last.clear();
        live.clear();
        Mask remaining = ((Mask(1) << 104) - 1) ^ used;
        pivot = remaining & -remaining;
        int index = 0;
        for (int i = 0; i < 104; ++i) {
            Mask bit = Mask(1) << i;
            code[i] = bit & (remaining ^ pivot) ? Small(1) << index++ : 0;
        }
        if (index != 64) throw std::runtime_error("unexpected tail size");
        for (int j = 0; j < int(masks.size()); ++j) {
            if (used & masks[j]) continue;
            live.push_back(j);
            Small x = pack(masks[j]);
            if (masks[j] & pivot) first.push_back(x);
            else pool.push_back(x);
        }
        last.insert(pool.begin(), pool.end());
    }

    void recover(const std::array<Small, 5>& chosen) const {
        for (int i = 0; i < 5; ++i) {
            auto it = std::find_if(live.begin(), live.end(), [&](int j) {
                return bool(masks[j] & pivot) == (i == 0) && pack(masks[j]) == chosen[i];
            });
            if (it == live.end()) throw std::logic_error("missing lift");
            put(lifts[*it], 3 + i);
        }
    }

    static void filter(const std::vector<Small>& from, std::vector<Small>& to, Small used) {
        to.resize(from.size());
        std::size_t length = 0;
        for (Small x : from) {
            to[length] = x;
            length += !(used & x);
        }
        to.resize(length);
    }

    bool solve() {
        // At each level choose the row covering the first remaining site.
        for (Small a : first) {
            filter(pool, second, a);
            Small left = ~a;
            for (Small b : second) {
                if (!(b & (left & -left))) continue;
                ++branches;
                filter(second, third, b);
                Small rest = left ^ b;
                for (Small c : third) {
                    if (!(c & (rest & -rest))) continue;
                    Small pair = rest ^ c;
                    for (Small d : third) {
                        if ((d & c) || !(d & (pair & -pair))) continue;
                        ++lookups;
                        if (!last.contains(pair ^ d)) continue;
                        recover({a, b, c, d, pair ^ d});
                        return true;
                    }
                }
            }
        }
        return false;
    }
};

// A batch shares the first two pairs. Mask order is significant for
// reproducible sampling without replacement of the third row.
struct Batch {
    std::vector<Mask> rows;
    Mask used;
    std::size_t cursor = 0;
    Cover65 cover;
    std::size_t dense = 0;
    std::vector<Mask> order, live;
    std::vector<std::size_t> expected;
    Small scored = 0, total = 0, min_total = 0;

    // Use incidence bitsets to count possible tail rows before committing
    // to any third row. A larger count is only a search heuristic.
    void rank() {
        std::size_t n = dense > rows.size()/16 ? rows.size() : dense*16;
        std::vector<std::pair<int,int>> scores;
        for (std::size_t i=0; i<n; ++i)
            std::swap(rows[i],rows[i + rng() % (rows.size()-i)]);
        std::size_t stride = (rows.size()+63)/64;
        std::vector<Small> incidence(104*stride);
        auto sites = [](Mask m, auto visit) {
            for (int k : {0,64})
                for (Small bits = Small(m >> k); bits; bits &= bits-1)
                    visit(k + std::countr_zero(bits));
        };
        for (std::size_t i=0; i<rows.size(); ++i)
            sites(rows[i],[&](int j){incidence[j*stride+i/64] |= Small(1)<<(i%64);});
        for (std::size_t i=0; i<n; ++i) {
            std::array<const Small*,13> col;
            int index=0, bad=0;
            sites(rows[i],[&](int j){col[index++]=incidence.data()+j*stride;});
            for (std::size_t j=0; j<stride; ++j) {
                Small any=0;
                for (auto ptr : col) any |= ptr[j];
                bad += std::popcount(any);
            }
            scores.emplace_back(bad,int(i));
        }
        scored += n;
        std::sort(scores.begin(),scores.end());
        order.clear();
        expected.clear();
        for (std::size_t i = 0; i < std::min(dense,n); ++i) {
            order.push_back(rows[scores[i].second]);
            expected.push_back(rows.size() - scores[i].first);
        }
    }

    void begin() {
        used = sample(2);
        rows.clear();
        for (Mask m : masks)
            if (!(m & used)) rows.push_back(m);
        if (rows.empty()) throw std::runtime_error("no eligible third row");
        if (dense) rank();
        cursor = 0;
    }

    bool trial() {
        if (!dense) {
            std::size_t j = cursor + rng() % (rows.size() - cursor);
            std::swap(rows[j], rows[cursor]);
        }
        Mask third = (dense ? order : rows)[cursor++];
        Mask free = ((Mask(1) << 104) - 1) ^ (used | third);
        Mask pivot = free & -free;
        if (dense) {
            // Use the least frequent site among the remaining 65.
            live.clear();
            int counts[104]{};
            for (Mask m : rows) if (!(m & third)) {
                live.push_back(m);
                for (int k : {0,64})
                    for (Small x=Small(m>>k); x; x&=x-1)
                        ++counts[k+std::countr_zero(x)];
            }
            if (live.size() != expected.at(cursor-1))
                throw std::logic_error("incidence count disagrees with direct filtering");
            int least = int(live.size())+1;
            for (int i=1; i<104; ++i)
                if ((free & (Mask(1)<<i)) && counts[i]<least) {
                    least = counts[i];
                    pivot = Mask(1)<<i;
                }
            total += live.size();
            min_total += least;
        }
        free ^= pivot;
        // The fixed point 0 was already coloured, hence low < 64.
#ifdef __BMI2__
        int low = std::popcount(Small(free));
#endif
        auto pack = [&](Mask x) {
#ifdef __BMI2__
            return Small(_pext_u64(Small(x), Small(free)) |
                         (_pext_u64(x >> 64, free >> 64) << low));
#else
            Small result = 0, weight = 1;
            for (Mask m = free; m; m &= m - 1, weight <<= 1)
                if (x & (m & -m)) result |= weight;
            return result;
#endif
        };
        cover.first.clear();
        cover.pool.clear();
        for (Mask x : dense ? live : rows) {
            if (x & third) continue;
            (x & pivot ? cover.first : cover.pool).push_back(pack(x));
        }
        if (!cover.solve()) return false;
        // Only look up lifts on success. This keeps the inner search
        // independent of the ordering of points within a row.
        auto lift = [&](Mask support) {
            auto it = std::find(masks.begin(), masks.end(), support);
            if (it == masks.end()) throw std::logic_error("missing support");
            return lifts[it - masks.begin()];
        };
        put(lift(third), 2);
        for (int i = 0; i < 5; ++i) {
            auto it = std::find_if(rows.begin(), rows.end(), [&](Mask x) {
                return !(third & x) && bool(x & pivot) == (i == 0) && pack(x) == cover.answer[i];
            });
            if (it == rows.end()) throw std::logic_error("missing final row");
            put(lift(*it), i + 3);
        }
        return true;
    }
};
}

int main(int argc, char** argv) try {
    bool alternate = false, dense = false, rare = false;
    if (argc < 3)
        throw std::runtime_error("usage: reflect207 seed trials [batch-size [--short-centre] [--dense] [--rare]] < library");
    for (int i=4; i<argc; ++i) {
        if (std::string(argv[i])=="--short-centre") alternate = true;
        else if (std::string(argv[i])=="--dense") dense = true;
        else if (std::string(argv[i])=="--rare") rare = true;
        else throw std::runtime_error("unknown option");
    }
    std::size_t batch_size = argc >= 4 ? std::stoul(argv[3]) : 0;
    if (argc >= 4 && !batch_size) throw std::runtime_error("expected a positive batch size");
    Small seed = std::stoull(argv[1]);
    int limit = std::stoi(argv[2]);
    if (limit < 1) throw std::runtime_error("expected a positive trial count");
    read();
    if (alternate) find_centres();
    rng.seed(seed);
    Tail tail;
    Batch batch;
    batch.cover.rare = rare;
    if (dense) batch.dense = batch_size;
    int done = 0;
    bool found = false;
    while (done < limit && !found) {
        ++done;
        if (batch_size) {
            if (batch.cursor == batch_size || batch.cursor == batch.rows.size()) batch.begin();
            found = batch.trial();
        } else {
            tail.prepare(sample());
            found = tail.solve();
        }
    }
    std::cerr << "{\"n\":207,\"seed\":" << seed << ",\"trials\":" << done
              << ",\"eligible\":" << masks.size();
    if (rare) std::cerr << ",\"rare\":true";
    if (alternate) std::cerr << ",\"short_centres\":" << short_centres.size();
    if (dense) std::cerr << ",\"dense\":true,\"scored\":" << batch.scored << ",\"tail_rows\":" << batch.total
                         << ",\"pivot_rows\":" << batch.min_total;
    if (batch_size)
        std::cerr << ",\"batch_size\":" << batch_size << ",\"branches\":" << batch.cover.branches
                  << ",\"union_hits\":" << batch.cover.union_hits;
    else
        std::cerr << ",\"branches\":" << branches << ",\"lookups\":" << lookups;
    std::cerr << ",\"found\":" << (found ? "true" : "false")
              << ",\"cpu_s\":" << double(std::clock()) / CLOCKS_PER_SEC << "}\n";
    if (found) std::cout << "cyclic\t207\t16\t0\t" << word << '\n';
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
