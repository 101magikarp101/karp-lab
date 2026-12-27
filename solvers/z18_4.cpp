#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr int N = 18;
constexpr int CELLS = N * N;

constexpr std::array<int64_t, N + 1> C3 = [] {
    std::array<int64_t, N + 1> t{};
    for (int k = 3; k <= N; ++k) {
        t[k] = static_cast<int64_t>(k) * (k - 1) * (k - 2) / 6;
    }
    return t;
}();

constexpr std::array<int64_t, N + 1> C4 = [] {
    std::array<int64_t, N + 1> t{};
    for (int k = 4; k <= N; ++k) {
        t[k] = static_cast<int64_t>(k) * (k - 1) * (k - 2) * (k - 3) / 24;
    }
    return t;
}();

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next_u64() {
        uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    inline uint32_t next_u32(uint32_t bound) {
        return static_cast<uint32_t>((__uint128_t(next_u64()) * bound) >> 64);
    }
    inline double next_double() {
        return (next_u64() >> 11) * (1.0 / 9007199254740992.0);
    }
};

struct Matrix {
    std::array<uint32_t, N> row{};
    std::array<uint32_t, N> col{};
    std::array<int, N> rdeg{};
    std::array<int, N> cdeg{};
    int weight = 0;
    int64_t k44 = 0;

    void clear() {
        row.fill(0);
        col.fill(0);
        rdeg.fill(0);
        cdeg.fill(0);
        weight = 0;
        k44 = 0;
    }

    inline bool get(int r, int c) const { return (row[r] >> c) & 1u; }

    int64_t full_k44() const {
        int64_t total = 0;
        for (int a = 0; a < N; ++a) {
            uint32_t ma = row[a];
            if (std::popcount(ma) < 4) continue;
            for (int b = a + 1; b < N; ++b) {
                uint32_t mab = ma & row[b];
                if (std::popcount(mab) < 4) continue;
                for (int c = b + 1; c < N; ++c) {
                    uint32_t mabc = mab & row[c];
                    if (std::popcount(mabc) < 4) continue;
                    for (int d = c + 1; d < N; ++d) {
                        int pc = std::popcount(mabc & row[d]);
                        if (pc >= 4) total += C4[pc];
                    }
                }
            }
        }
        return total;
    }

    void recompute_meta() {
        weight = 0;
        col.fill(0);
        cdeg.fill(0);
        for (int r = 0; r < N; ++r) {
            rdeg[r] = std::popcount(row[r]);
            weight += rdeg[r];
            uint32_t m = row[r];
            while (m) {
                int c = std::countr_zero(m);
                col[c] |= (1u << r);
                ++cdeg[c];
                m &= m - 1;
            }
        }
        k44 = full_k44();
    }

    static inline int64_t impact_from_side(const std::array<uint32_t, N>& lines,
                                           uint32_t base, uint32_t others) {
        uint32_t pm[N];
        int k = 0;
        while (others) {
            int idx = std::countr_zero(others);
            others &= others - 1;
            uint32_t m = base & lines[idx];
            if (std::popcount(m) >= 3) pm[k++] = m;
        }
        if (k < 3) return 0;

        int64_t delta = 0;
        for (int i = 0; i < k - 2; ++i) {
            uint32_t mi = pm[i];
            for (int j = i + 1; j < k - 1; ++j) {
                uint32_t mij = mi & pm[j];
                if (std::popcount(mij) < 3) continue;
                for (int l = j + 1; l < k; ++l) {
                    int pc = std::popcount(mij & pm[l]);
                    if (pc >= 3) delta += C3[pc];
                }
            }
        }
        return delta;
    }

    inline int64_t cell_k44_impact(int r, int c) const {
        uint32_t row_base = row[r] & ~(1u << c);
        int rb = std::popcount(row_base);
        if (rb < 3) return 0;
        uint32_t col_others = col[c] & ~(1u << r);
        int co = std::popcount(col_others);
        if (co < 3) return 0;
        // Iterate over the smaller side to minimize triple count.
        if (co <= rb) {
            return impact_from_side(row, row_base, col_others);
        }
        return impact_from_side(col, col_others, row_base);
    }

    inline void toggle_raw(int r, int c) {
        uint32_t bit_c = 1u << c;
        uint32_t bit_r = 1u << r;
        if (row[r] & bit_c) {
            row[r] ^= bit_c;
            col[c] ^= bit_r;
            --rdeg[r];
            --cdeg[c];
            --weight;
        } else {
            row[r] |= bit_c;
            col[c] |= bit_r;
            ++rdeg[r];
            ++cdeg[c];
            ++weight;
        }
    }

    inline int64_t flip(int r, int c) {
        int64_t imp = cell_k44_impact(r, c);
        uint32_t bit_c = 1u << c;
        uint32_t bit_r = 1u << r;
        if (row[r] & bit_c) {
            row[r] ^= bit_c;
            col[c] ^= bit_r;
            --rdeg[r];
            --cdeg[c];
            --weight;
            k44 -= imp;
            return -imp;
        } else {
            row[r] |= bit_c;
            col[c] |= bit_r;
            ++rdeg[r];
            ++cdeg[c];
            ++weight;
            k44 += imp;
            return imp;
        }
    }

    inline int64_t swap_cells(int r1, int c1, int r0, int c0) {
        int64_t d1 = flip(r1, c1);
        int64_t d2 = flip(r0, c0);
        return d1 + d2;
    }

    inline void undo_swap(int r1, int c1, int r0, int c0, int64_t old_k44) {
        toggle_raw(r0, c0);
        toggle_raw(r1, c1);
        k44 = old_k44;
    }

    void init_balanced_weight(int W, Rng& rng) {
        clear();
        std::array<int, N> target_r{};
        int base = W / N, rem = W % N;
        for (int r = 0; r < N; ++r) target_r[r] = base + (r < rem ? 1 : 0);
        for (int i = N - 1; i > 0; --i) {
            std::swap(target_r[i], target_r[rng.next_u32(i + 1)]);
        }
        std::array<int, N> cur_c{};
        for (int r = 0; r < N; ++r) {
            std::array<std::pair<int, int>, N> order{};
            for (int c = 0; c < N; ++c) {
                order[c] = {cur_c[c] * 32 + static_cast<int>(rng.next_u32(32)), c};
            }
            std::sort(order.begin(), order.end());
            for (int k = 0; k < target_r[r]; ++k) {
                int c = order[k].second;
                row[r] |= (1u << c);
                ++cur_c[c];
            }
        }
        recompute_meta();
    }

    bool load_file(const std::string& path) {
        std::ifstream in(path);
        if (!in) return false;
        clear();
        std::string line;
        int r = 0;
        while (std::getline(in, line)) {
            size_t a = line.find_first_not_of(" \t\r\n");
            if (a == std::string::npos) continue;
            size_t b = line.find_last_not_of(" \t\r\n");
            std::string s = line.substr(a, b - a + 1);
            if (s[0] == '#') continue;
            if (r >= N || static_cast<int>(s.size()) != N) return false;
            for (int c = 0; c < N; ++c) {
                if (s[c] == '1') row[r] |= (1u << c);
                else if (s[c] != '0') return false;
            }
            ++r;
        }
        if (r != N) return false;
        recompute_meta();
        return true;
    }

    std::string to_string() const {
        std::ostringstream os;
        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                os << ((row[r] >> c) & 1u ? '1' : '0');
            }
            os << '\n';
        }
        return os.str();
    }
};

struct OrbitSpace {
    std::vector<std::vector<std::pair<int, int>>> orbits;
    std::string name;
};

OrbitSpace build_orbits(const std::string& sym) {
    OrbitSpace os;
    os.name = sym;
    std::array<std::array<int, N>, N> seen{};
    for (auto& r : seen) r.fill(0);

    auto make_involution = [](int fixed) {
        std::array<int, N> P{};
        int pairs = (N - fixed) / 2;
        for (int i = 0; i < pairs; ++i) {
            P[2 * i] = 2 * i + 1;
            P[2 * i + 1] = 2 * i;
        }
        for (int i = 2 * pairs; i < N; ++i) P[i] = i;
        return P;
    };

    auto make_z3 = [](int fixed) {
        std::array<int, N> P{};
        int cycles = (N - fixed) / 3;
        for (int i = 0; i < cycles; ++i) {
            P[3 * i] = 3 * i + 1;
            P[3 * i + 1] = 3 * i + 2;
            P[3 * i + 2] = 3 * i;
        }
        for (int i = 3 * cycles; i < N; ++i) P[i] = i;
        return P;
    };

    auto make_z4 = []() {
        std::array<int, N> P{};
        for (int i = 0; i < 4; ++i) {
            P[4 * i] = 4 * i + 1;
            P[4 * i + 1] = 4 * i + 2;
            P[4 * i + 2] = 4 * i + 3;
            P[4 * i + 3] = 4 * i;
        }
        P[16] = 16;
        P[17] = 17;
        return P;
    };

    // Apply generators via BFS to handle non-cyclic groups (like D3, Z2xZ2) cleanly.
    auto generators = [&](int r, int c) -> std::vector<std::pair<int, int>> {
        if (sym == "sym") return {{c, r}};
        if (sym == "pol0") { auto P = make_involution(0); return {{P[c], r}}; }
        if (sym == "pol2") { auto P = make_involution(2); return {{P[c], r}}; }
        if (sym == "pol4") { auto P = make_involution(4); return {{P[c], r}}; }
        if (sym == "pol6") { auto P = make_involution(6); return {{P[c], r}}; }
        if (sym == "z2_0") { auto P = make_involution(0); return {{P[r], P[c]}}; }
        if (sym == "z2_2") { auto P = make_involution(2); return {{P[r], P[c]}}; }
        if (sym == "z2_4") { auto P = make_involution(4); return {{P[r], P[c]}}; }
        if (sym == "z2_row") { auto P = make_involution(0); return {{P[r], c}}; }
        if (sym == "z3_0") { auto P = make_z3(0); return {{P[r], P[c]}}; }
        if (sym == "z3_3") { auto P = make_z3(3); return {{P[r], P[c]}}; }
        if (sym == "z3_6") { auto P = make_z3(6); return {{P[r], P[c]}}; }
        if (sym == "z4_2") { auto P = make_z4(); return {{P[r], P[c]}}; }
        if (sym == "z4_pol2") { auto P = make_z4(); return {{P[c], r}}; }
        if (sym == "z6_0") {
            return {{(r / 6) * 6 + ((r + 1) % 6), (c / 6) * 6 + ((c + 1) % 6)}};
        }
        if (sym == "z3_sym") {
            auto P = make_z3(0);
            return {{P[r], P[c]}, {c, r}};
        }
        if (sym == "z3_3_sym") {
            auto P = make_z3(3);
            return {{P[r], P[c]}, {c, r}};
        }
        if (sym == "z2_2_sym") {
            auto P = make_involution(2);
            return {{P[r], P[c]}, {c, r}};
        }
        if (sym == "z2xz2") {
            auto g1 = [](int x) { return x < 16 ? (x ^ 1) : x; };
            auto g2 = [](int x) { return x < 16 ? (x ^ 2) : x; };
            return {{g1(r), g1(c)}, {g2(r), g2(c)}};
        }
        return {{r, c}};
    };

    for (int r = 0; r < N; ++r) {
        for (int c = 0; c < N; ++c) {
            if (seen[r][c]) continue;
            std::vector<std::pair<int, int>> orb;
            orb.push_back({r, c});
            seen[r][c] = 1;
            for (size_t head = 0; head < orb.size(); ++head) {
                auto [cr, cc] = orb[head];
                for (auto [nr, nc] : generators(cr, cc)) {
                    if (!seen[nr][nc]) {
                        seen[nr][nc] = 1;
                        orb.push_back({nr, nc});
                    }
                }
            }
            os.orbits.push_back(std::move(orb));
        }
    }
    return os;
}

bool self_test() {
    Rng rng(123456789ULL);
    Matrix m;
    m.init_balanced_weight(197, rng);
    if (m.k44 != m.full_k44()) {
        std::cerr << "FAIL init k44 mismatch\n";
        return false;
    }
    for (int step = 0; step < 5000; ++step) {
        int r = static_cast<int>(rng.next_u32(N));
        int c = static_cast<int>(rng.next_u32(N));
        m.flip(r, c);
        if (step % 25 == 0) {
            int64_t exact = m.full_k44();
            if (exact != m.k44) {
                std::cerr << "FAIL flip mismatch at step " << step << "\n";
                return false;
            }
        }
    }
    for (int step = 0; step < 1000; ++step) {
        int r1, c1, r0, c0;
        do { r1 = rng.next_u32(N); c1 = rng.next_u32(N); } while (!m.get(r1, c1));
        do { r0 = rng.next_u32(N); c0 = rng.next_u32(N); } while (m.get(r0, c0));
        int64_t old_k = m.k44;
        m.swap_cells(r1, c1, r0, c0);
        if (step & 1) m.undo_swap(r1, c1, r0, c0, old_k);
        if (step % 20 == 0) {
            if (m.full_k44() != m.k44) {
                std::cerr << "FAIL swap/undo mismatch at step " << step << "\n";
                return false;
            }
        }
    }
    std::cout << "PASS z18_4 incremental K44 self-test (6000 flips/swaps/undos)\n";
    return true;
}

struct SearchStats {
    uint64_t steps = 0;
    int64_t best_k44 = std::numeric_limits<int64_t>::max();
    int best_weight = 0;
    bool solved = false;
    Matrix best_mat;
};

void adjust_to_weight(Matrix& m, int target_w, Rng& rng) {
    while (m.weight < target_w) {
        int64_t best_imp = std::numeric_limits<int64_t>::max();
        std::vector<std::pair<int, int>> ties;
        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                if (m.get(r, c)) continue;
                int64_t imp = m.cell_k44_impact(r, c);
                if (imp < best_imp) {
                    best_imp = imp;
                    ties.clear();
                    ties.push_back({r, c});
                } else if (imp == best_imp) {
                    ties.push_back({r, c});
                }
            }
        }
        auto [r, c] = ties[rng.next_u32(ties.size())];
        m.flip(r, c);
    }
    while (m.weight > target_w) {
        int64_t best_imp = -1;
        std::vector<std::pair<int, int>> ties;
        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                if (!m.get(r, c)) continue;
                int64_t imp = m.cell_k44_impact(r, c);
                if (imp > best_imp) {
                    best_imp = imp;
                    ties.clear();
                    ties.push_back({r, c});
                } else if (imp == best_imp) {
                    ties.push_back({r, c});
                }
            }
        }
        auto [r, c] = ties[rng.next_u32(ties.size())];
        m.flip(r, c);
    }
}

void run_tabu(Matrix m, int target_w, uint64_t max_steps, Rng& rng,
              SearchStats& stats, double deadline_s,
              std::chrono::steady_clock::time_point t0) {
    adjust_to_weight(m, target_w, rng);
    if (m.k44 < stats.best_k44) {
        stats.best_k44 = m.k44;
        stats.best_weight = m.weight;
        stats.best_mat = m;
    }
    if (m.k44 == 0 && m.full_k44() == 0) {
        stats.solved = true;
        return;
    }

    std::array<uint64_t, CELLS> tabu_until{};
    uint64_t local_best = static_cast<uint64_t>(m.k44);
    uint64_t stag = 0;
    const uint64_t kick_limit = 350;

    std::vector<std::pair<int64_t, int>> ones;
    std::vector<std::pair<int64_t, int>> zeros;
    ones.reserve(CELLS);
    zeros.reserve(CELLS);

    for (uint64_t iter = 1; iter <= max_steps; ++iter) {
        ++stats.steps;
        if ((iter & 127) == 0) {
            double elapsed = std::chrono::duration<double>(
                                 std::chrono::steady_clock::now() - t0)
                                 .count();
            if (elapsed >= deadline_s) break;
        }

        ones.clear();
        zeros.clear();
        for (int r = 0; r < N; ++r) {
            for (int c = 0; c < N; ++c) {
                int id = r * N + c;
                if (m.get(r, c)) {
                    int64_t imp = m.cell_k44_impact(r, c);
                    if (imp > 0) ones.push_back({imp, id});
                } else {
                    int64_t imp = m.cell_k44_impact(r, c);
                    zeros.push_back({imp, id});
                }
            }
        }
        if (ones.empty()) {
            if (m.full_k44() == 0) {
                stats.best_k44 = 0;
                stats.best_weight = m.weight;
                stats.best_mat = m;
                stats.solved = true;
                return;
            }
            m.recompute_meta();
            continue;
        }

        int top1 = std::min<int>(ones.size(), 24);
        std::partial_sort(ones.begin(), ones.begin() + top1, ones.end(),
                          [](const auto& a, const auto& b) { return a.first > b.first; });
        int top0 = std::min<int>(zeros.size(), 30);
        std::partial_sort(zeros.begin(), zeros.begin() + top0, zeros.end(),
                          [](const auto& a, const auto& b) { return a.first < b.first; });

        int64_t best_delta = std::numeric_limits<int64_t>::max();
        int best_id1 = -1, best_id0 = -1;
        int ties = 0;

        for (int i = 0; i < top1; ++i) {
            int id1 = ones[i].second;
            int r1 = id1 / N, c1 = id1 % N;
            bool t1 = (tabu_until[id1] > iter);
            int64_t old_k = m.k44;
            int64_t d_rem = -ones[i].first;
            m.toggle_raw(r1, c1);
            m.k44 = old_k + d_rem;
            for (int j = 0; j < top0; ++j) {
                int id0 = zeros[j].second;
                int r0 = id0 / N, c0 = id0 % N;
                bool is_tabu = t1 || (tabu_until[id0] > iter);
                int64_t d_add = m.cell_k44_impact(r0, c0);
                int64_t delta = d_rem + d_add;
                if (is_tabu && old_k + delta >= static_cast<int64_t>(local_best)) {
                    continue;
                }
                if (delta < best_delta) {
                    best_delta = delta;
                    best_id1 = id1;
                    best_id0 = id0;
                    ties = 1;
                } else if (delta == best_delta) {
                    ++ties;
                    if (rng.next_u32(ties) == 0) {
                        best_id1 = id1;
                        best_id0 = id0;
                    }
                }
            }
            m.toggle_raw(r1, c1);
            m.k44 = old_k;
        }

        if (best_id1 < 0) {
            best_id1 = ones[rng.next_u32(top1)].second;
            best_id0 = zeros[rng.next_u32(top0)].second;
        }

        m.swap_cells(best_id1 / N, best_id1 % N, best_id0 / N, best_id0 % N);
        uint64_t tenure = 8 + rng.next_u32(15);
        tabu_until[best_id1] = iter + tenure;
        tabu_until[best_id0] = iter + tenure;

        if (m.k44 < static_cast<int64_t>(local_best)) {
            local_best = static_cast<uint64_t>(m.k44);
            stag = 0;
        } else {
            ++stag;
        }

        if (m.k44 < stats.best_k44) {
            stats.best_k44 = m.k44;
            stats.best_weight = m.weight;
            stats.best_mat = m;
            if (m.k44 == 0 && m.full_k44() == 0) {
                stats.solved = true;
                return;
            }
        }

        if (stag >= kick_limit) {
            stag = 0;
            uint32_t kind = rng.next_u32(4);
            if (kind == 0) {
                m.init_balanced_weight(target_w, rng);
            } else if (kind == 1) {
                if (stats.best_mat.weight == target_w) m = stats.best_mat;
                int k_swaps = 6 + rng.next_u32(10);
                for (int k = 0; k < k_swaps; ++k) {
                    int r1, c1, r0, c0;
                    do { r1 = rng.next_u32(N); c1 = rng.next_u32(N); } while (!m.get(r1, c1));
                    do { r0 = rng.next_u32(N); c0 = rng.next_u32(N); } while (m.get(r0, c0));
                    m.swap_cells(r1, c1, r0, c0);
                }
            } else {
                int k_sw = 8 + rng.next_u32(12);
                for (int k = 0; k < k_sw; ++k) {
                    int r1 = rng.next_u32(N), r2 = rng.next_u32(N - 1);
                    if (r2 >= r1) ++r2;
                    uint32_t m10 = m.row[r1] & ~m.row[r2];
                    uint32_t m01 = m.row[r2] & ~m.row[r1];
                    if (!m10 || !m01) continue;
                    int s1 = rng.next_u32(std::popcount(m10));
                    uint32_t t = m10;
                    while (s1--) t &= t - 1;
                    int c1 = std::countr_zero(t);
                    int s2 = rng.next_u32(std::popcount(m01));
                    t = m01;
                    while (s2--) t &= t - 1;
                    int c2 = std::countr_zero(t);
                    m.flip(r1, c1);
                    m.flip(r2, c2);
                    m.flip(r1, c2);
                    m.flip(r2, c1);
                }
            }
            local_best = static_cast<uint64_t>(m.k44);
            tabu_until.fill(0);
        }
    }
}

void run_pt(int target_w, const Matrix* init_mat, uint64_t max_sweeps, Rng& rng,
            SearchStats& stats, double deadline_s,
            std::chrono::steady_clock::time_point t0) {
    constexpr int R = 14;
    std::array<double, R> temps{};
    const double t_min = 0.25, t_max = 32.0;
    for (int i = 0; i < R; ++i) {
        temps[i] = t_min * std::pow(t_max / t_min, static_cast<double>(i) / (R - 1));
    }
    std::array<double, R> inv_t{};
    for (int i = 0; i < R; ++i) inv_t[i] = 1.0 / temps[i];

    std::array<Matrix, R> reps{};
    for (int i = 0; i < R; ++i) {
        if (init_mat && i % 3 == 0) {
            reps[i] = *init_mat;
            adjust_to_weight(reps[i], target_w, rng);
            for (int k = 0; k < i * 3; ++k) {
                int r1, c1, r0, c0;
                do { r1 = rng.next_u32(N); c1 = rng.next_u32(N); } while (!reps[i].get(r1, c1));
                do { r0 = rng.next_u32(N); c0 = rng.next_u32(N); } while (reps[i].get(r0, c0));
                reps[i].swap_cells(r1, c1, r0, c0);
            }
        } else {
            reps[i].init_balanced_weight(target_w, rng);
        }
        if (reps[i].k44 < stats.best_k44) {
            stats.best_k44 = reps[i].k44;
            stats.best_weight = reps[i].weight;
            stats.best_mat = reps[i];
            if (reps[i].k44 == 0 && reps[i].full_k44() == 0) {
                stats.solved = true;
                return;
            }
        }
    }

    constexpr int INNER = 250;
    for (uint64_t sweep = 0; sweep < max_sweeps; ++sweep) {
        if ((sweep & 31) == 0) {
            double elapsed = std::chrono::duration<double>(
                                 std::chrono::steady_clock::now() - t0)
                                 .count();
            if (elapsed >= deadline_s) break;
        }

        for (int rep = 0; rep < R; ++rep) {
            Matrix& m = reps[rep];
            double beta = inv_t[rep];
            for (int k = 0; k < INNER; ++k) {
                ++stats.steps;
                if ((k & 3) == 0) {
                    int r1 = rng.next_u32(N);
                    int r2 = rng.next_u32(N - 1);
                    if (r2 >= r1) ++r2;
                    uint32_t m10 = m.row[r1] & ~m.row[r2];
                    uint32_t m01 = m.row[r2] & ~m.row[r1];
                    if (!m10 || !m01) continue;
                    int s1 = rng.next_u32(std::popcount(m10));
                    uint32_t t = m10;
                    while (s1--) t &= t - 1;
                    int c1 = std::countr_zero(t);
                    int s2 = rng.next_u32(std::popcount(m01));
                    t = m01;
                    while (s2--) t &= t - 1;
                    int c2 = std::countr_zero(t);

                    int64_t old_k = m.k44;
                    int64_t d = 0;
                    d += m.flip(r1, c1);
                    d += m.flip(r2, c2);
                    d += m.flip(r1, c2);
                    d += m.flip(r2, c1);
                    if (d <= 0 || rng.next_double() < std::exp(-static_cast<double>(d) * beta)) {
                        if (m.k44 < stats.best_k44) {
                            stats.best_k44 = m.k44;
                            stats.best_weight = m.weight;
                            stats.best_mat = m;
                            if (m.k44 == 0 && m.full_k44() == 0) {
                                stats.solved = true;
                                return;
                            }
                        }
                    } else {
                        m.toggle_raw(r2, c1);
                        m.toggle_raw(r1, c2);
                        m.toggle_raw(r2, c2);
                        m.toggle_raw(r1, c1);
                        m.k44 = old_k;
                    }
                } else {
                    int r1, c1, r0, c0;
                    do { r1 = rng.next_u32(N); c1 = rng.next_u32(N); } while (!m.get(r1, c1));
                    do { r0 = rng.next_u32(N); c0 = rng.next_u32(N); } while (m.get(r0, c0));
                    int64_t old_k = m.k44;
                    int64_t d = m.swap_cells(r1, c1, r0, c0);
                    if (d <= 0 || rng.next_double() < std::exp(-static_cast<double>(d) * beta)) {
                        if (m.k44 < stats.best_k44) {
                            stats.best_k44 = m.k44;
                            stats.best_weight = m.weight;
                            stats.best_mat = m;
                            if (m.k44 == 0 && m.full_k44() == 0) {
                                stats.solved = true;
                                return;
                            }
                        }
                    } else {
                        m.undo_swap(r1, c1, r0, c0, old_k);
                    }
                }
            }
        }

        int parity = static_cast<int>(sweep & 1);
        for (int i = parity; i < R - 1; i += 2) {
            double delta_b = inv_t[i] - inv_t[i + 1];
            double delta_e = static_cast<double>(reps[i + 1].k44 - reps[i].k44);
            if (delta_e <= 0.0 || rng.next_double() < std::exp(-delta_b * delta_e)) {
                std::swap(reps[i], reps[i + 1]);
            }
        }
    }
}

// Unrestricted free-weight Parallel Tempering minimizing K44 + lambda * max(0, target_w - w).
// Allowing weight to dip gently below target_w lets chains cross barriers along the K44=0 manifold.
void run_free_pt(int target_w, double lambda, const Matrix* init_mat,
                 uint64_t max_sweeps, Rng& rng, SearchStats& stats,
                 double deadline_s, std::chrono::steady_clock::time_point t0) {
    constexpr int R = 14;
    std::array<double, R> temps{};
    const double t_min = 0.15, t_max = 12.0;
    for (int i = 0; i < R; ++i) {
        temps[i] = t_min * std::pow(t_max / t_min, static_cast<double>(i) / (R - 1));
    }
    std::array<double, R> inv_t{};
    for (int i = 0; i < R; ++i) inv_t[i] = 1.0 / temps[i];

    auto energy = [&](const Matrix& mat) -> double {
        double pen = 0.0;
        if (mat.weight < target_w) pen = lambda * static_cast<double>(target_w - mat.weight);
        else if (mat.weight > target_w) pen = 0.5 * lambda * static_cast<double>(mat.weight - target_w);
        return static_cast<double>(mat.k44) + pen;
    };

    std::array<Matrix, R> reps{};
    std::array<double, R> cur_e{};
    for (int i = 0; i < R; ++i) {
        if (init_mat && i % 4 == 0) {
            reps[i] = *init_mat;
        } else {
            reps[i].init_balanced_weight(target_w - 4 + (i % 5), rng);
        }
        cur_e[i] = energy(reps[i]);
        if (reps[i].weight >= target_w && reps[i].k44 < stats.best_k44) {
            stats.best_k44 = reps[i].k44;
            stats.best_weight = reps[i].weight;
            stats.best_mat = reps[i];
            if (reps[i].k44 == 0 && reps[i].full_k44() == 0) {
                stats.solved = true;
                return;
            }
        }
    }

    constexpr int INNER = 300;
    for (uint64_t sweep = 0; sweep < max_sweeps; ++sweep) {
        if ((sweep & 31) == 0) {
            double elapsed = std::chrono::duration<double>(
                                 std::chrono::steady_clock::now() - t0)
                                 .count();
            if (elapsed >= deadline_s) break;
        }

        for (int rep = 0; rep < R; ++rep) {
            Matrix& m = reps[rep];
            double beta = inv_t[rep];
            for (int k = 0; k < INNER; ++k) {
                ++stats.steps;
                if ((k & 1) == 0) {
                    // Single cell flip (lets weight breathe smoothly)
                    int r = static_cast<int>(rng.next_u32(N));
                    int c = static_cast<int>(rng.next_u32(N));
                    int64_t old_k = m.k44;
                    m.flip(r, c);
                    double new_e = energy(m);
                    double d = new_e - cur_e[rep];
                    if (d <= 0.0 || rng.next_double() < std::exp(-d * beta)) {
                        cur_e[rep] = new_e;
                        if (m.weight >= target_w && m.k44 < stats.best_k44) {
                            stats.best_k44 = m.k44;
                            stats.best_weight = m.weight;
                            stats.best_mat = m;
                            if (m.k44 == 0 && m.full_k44() == 0) {
                                stats.solved = true;
                                return;
                            }
                        }
                    } else {
                        m.toggle_raw(r, c);
                        m.k44 = old_k;
                    }
                } else {
                    // 1-0 swap (moves along iso-weight surface)
                    int r1, c1, r0, c0;
                    do { r1 = rng.next_u32(N); c1 = rng.next_u32(N); } while (!m.get(r1, c1));
                    do { r0 = rng.next_u32(N); c0 = rng.next_u32(N); } while (m.get(r0, c0));
                    int64_t old_k = m.k44;
                    int64_t dk = m.swap_cells(r1, c1, r0, c0);
                    if (dk <= 0 || rng.next_double() < std::exp(-static_cast<double>(dk) * beta)) {
                        cur_e[rep] += static_cast<double>(dk);
                        if (m.weight >= target_w && m.k44 < stats.best_k44) {
                            stats.best_k44 = m.k44;
                            stats.best_weight = m.weight;
                            stats.best_mat = m;
                            if (m.k44 == 0 && m.full_k44() == 0) {
                                stats.solved = true;
                                return;
                            }
                        }
                    } else {
                        m.undo_swap(r1, c1, r0, c0, old_k);
                    }
                }
            }
        }

        int parity = static_cast<int>(sweep & 1);
        for (int i = parity; i < R - 1; i += 2) {
            double delta_b = inv_t[i] - inv_t[i + 1];
            double delta_e = cur_e[i + 1] - cur_e[i];
            if (delta_e <= 0.0 || rng.next_double() < std::exp(-delta_b * delta_e)) {
                std::swap(reps[i], reps[i + 1]);
                std::swap(cur_e[i], cur_e[i + 1]);
            }
        }
    }
}

// Parallel Tempering over orbit space (gentle linear weight slope + 1-orbit flips + 2-orbit swaps + asymmetric polish).
void run_sym(const std::string& sym_name, int target_w, double lambda,
             uint64_t max_sweeps, Rng& rng, SearchStats& stats,
             double deadline_s, std::chrono::steady_clock::time_point t0) {
    OrbitSpace os = build_orbits(sym_name);
    int n_orb = static_cast<int>(os.orbits.size());

    constexpr int R = 12;
    std::array<double, R> temps{};
    const double t_min = 0.15, t_max = 22.0;
    for (int i = 0; i < R; ++i) {
        temps[i] = t_min * std::pow(t_max / t_min, static_cast<double>(i) / (R - 1));
    }
    std::array<double, R> inv_t{};
    for (int i = 0; i < R; ++i) inv_t[i] = 1.0 / temps[i];

    auto energy = [&](const Matrix& mat) -> double {
        double pen_w = 0.0;
        if (mat.weight < target_w) {
            pen_w = lambda * static_cast<double>(target_w - mat.weight);
        } else if (mat.weight > target_w) {
            pen_w = 0.5 * lambda * static_cast<double>(mat.weight - target_w);
        }
        return static_cast<double>(mat.k44) + pen_w;
    };

    std::array<Matrix, R> reps{};
    std::array<std::vector<uint8_t>, R> vals{};
    std::array<double, R> cur_e{};

    for (int rep = 0; rep < R; ++rep) {
        vals[rep].assign(n_orb, 0);
        reps[rep].clear();
        std::vector<int> perm(n_orb);
        std::iota(perm.begin(), perm.end(), 0);
        for (int i = n_orb - 1; i > 0; --i) {
            std::swap(perm[i], perm[rng.next_u32(i + 1)]);
        }
        for (int oi : perm) {
            if (reps[rep].weight + static_cast<int>(os.orbits[oi].size()) <= target_w) {
                vals[rep][oi] = 1;
                for (auto [r, c] : os.orbits[oi]) reps[rep].flip(r, c);
            }
        }
        cur_e[rep] = energy(reps[rep]);
    }

    int64_t last_polish_steps = -1000000;
    constexpr int INNER = 200;

    for (uint64_t sweep = 0; sweep < max_sweeps; ++sweep) {
        if ((sweep & 31) == 0) {
            double elapsed = std::chrono::duration<double>(
                                 std::chrono::steady_clock::now() - t0)
                                 .count();
            if (elapsed >= deadline_s) break;
        }

        for (int rep = 0; rep < R; ++rep) {
            Matrix& m = reps[rep];
            auto& val = vals[rep];
            double beta = inv_t[rep];

            for (int k = 0; k < INNER; ++k) {
                ++stats.steps;
                if ((k & 3) != 3) {
                    // 75%: single orbit flip
                    int oi = static_cast<int>(rng.next_u32(n_orb));
                    int64_t old_k = m.k44;
                    for (auto [r, c] : os.orbits[oi]) m.flip(r, c);
                    double new_e = energy(m);
                    double d = new_e - cur_e[rep];
                    if (d <= 0.0 || rng.next_double() < std::exp(-d * beta)) {
                        val[oi] ^= 1;
                        cur_e[rep] = new_e;
                    } else {
                        for (auto [r, c] : os.orbits[oi]) m.toggle_raw(r, c);
                        m.k44 = old_k;
                        continue;
                    }
                } else {
                    // 25%: two-orbit swap (one ON -> OFF, one OFF -> ON)
                    int o1 = static_cast<int>(rng.next_u32(n_orb));
                    int o0 = static_cast<int>(rng.next_u32(n_orb));
                    int tries = 0;
                    while (!val[o1] && ++tries < 8) o1 = static_cast<int>(rng.next_u32(n_orb));
                    tries = 0;
                    while (val[o0] && ++tries < 8) o0 = static_cast<int>(rng.next_u32(n_orb));
                    if (!val[o1] || val[o0] || o1 == o0) continue;

                    int64_t old_k = m.k44;
                    for (auto [r, c] : os.orbits[o1]) m.flip(r, c);
                    for (auto [r, c] : os.orbits[o0]) m.flip(r, c);
                    double new_e = energy(m);
                    double d = new_e - cur_e[rep];
                    if (d <= 0.0 || rng.next_double() < std::exp(-d * beta)) {
                        val[o1] = 0;
                        val[o0] = 1;
                        cur_e[rep] = new_e;
                    } else {
                        for (auto [r, c] : os.orbits[o0]) m.toggle_raw(r, c);
                        for (auto [r, c] : os.orbits[o1]) m.toggle_raw(r, c);
                        m.k44 = old_k;
                        continue;
                    }
                }

                if (m.weight >= target_w && m.k44 < stats.best_k44) {
                    stats.best_k44 = m.k44;
                    stats.best_weight = m.weight;
                    stats.best_mat = m;
                    if (m.k44 == 0 && m.full_k44() == 0) {
                        stats.solved = true;
                        return;
                    }
                }

                // Symmetry-breaking asymmetric Tabu polish on elite skeletons
                if (rep <= 2 &&
                    ((m.weight >= target_w - 2 && m.k44 == 0) ||
                     (m.weight >= target_w && m.k44 <= 12))) {
                    if (static_cast<int64_t>(stats.steps) - last_polish_steps >= 250000) {
                        last_polish_steps = static_cast<int64_t>(stats.steps);
                        run_tabu(m, target_w, 2000, rng, stats, deadline_s, t0);
                        if (stats.solved) return;
                    }
                }
            }
        }

        int parity = static_cast<int>(sweep & 1);
        for (int i = parity; i < R - 1; i += 2) {
            double delta_b = inv_t[i] - inv_t[i + 1];
            double delta_e = cur_e[i + 1] - cur_e[i];
            if (delta_e <= 0.0 || rng.next_double() < std::exp(-delta_b * delta_e)) {
                std::swap(reps[i], reps[i + 1]);
                std::swap(vals[i], vals[i + 1]);
                std::swap(cur_e[i], cur_e[i + 1]);
            }
        }
    }
}

}  // namespace

int main(int argc, char** argv) {
    int target_w = 197;
    uint64_t seed = 1;
    double seconds = 30.0;
    double lambda = 4.0;
    std::string mode = "auto";
    std::string sym = "pol2";
    std::string init_path;
    std::string out_path;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--test") {
            return self_test() ? 0 : 1;
        } else if (arg == "--target" && i + 1 < argc) {
            target_w = std::atoi(argv[++i]);
        } else if (arg == "--seed" && i + 1 < argc) {
            seed = std::strtoull(argv[++i], nullptr, 10);
        } else if (arg == "--seconds" && i + 1 < argc) {
            seconds = std::atof(argv[++i]);
        } else if (arg == "--lambda" && i + 1 < argc) {
            lambda = std::atof(argv[++i]);
        } else if (arg == "--mode" && i + 1 < argc) {
            mode = argv[++i];
        } else if (arg == "--sym" && i + 1 < argc) {
            sym = argv[++i];
        } else if (arg == "--init" && i + 1 < argc) {
            init_path = argv[++i];
        } else if (arg == "--out" && i + 1 < argc) {
            out_path = argv[++i];
        } else {
            std::cerr << "Unknown arg: " << arg << "\n";
            return 2;
        }
    }

    Rng rng(seed);
    Matrix init_mat;
    bool has_init = false;
    if (!init_path.empty()) {
        if (!init_mat.load_file(init_path)) {
            std::cerr << "Failed to load init matrix: " << init_path << "\n";
            return 2;
        }
        has_init = true;
    }

    auto t0 = std::chrono::steady_clock::now();
    SearchStats stats;

    static const std::vector<std::string> syms = {
        "pol2", "pol4", "pol0", "pol6",
        "sym", "z2_0", "z2_2", "z2_4", "z2_row",
        "z3_0", "z3_3", "z3_6", "z4_2", "z4_pol2",
        "z6_0", "z3_sym", "z3_3_sym", "z2_2_sym", "z2xz2"
    };
    static const std::array<double, 4> lambdas = {2.5, 3.5, 5.0, 7.0};

    if (mode == "auto") {
        lambda = lambdas[(seed / 10) % lambdas.size()];
        int bucket = static_cast<int>(seed % 10);
        if (bucket <= 4) {
            mode = "sym";
            sym = syms[(seed / 10 + bucket) % syms.size()];
        } else if (bucket <= 7) {
            mode = "free";
        } else if (bucket == 8) {
            mode = "pt";
        } else {
            mode = "tabu";
        }
    }

    if (mode == "free") {
        run_free_pt(target_w, lambda, has_init ? &init_mat : nullptr,
                    100000000ULL, rng, stats, seconds, t0);
    } else if (mode == "pt") {
        run_pt(target_w, has_init ? &init_mat : nullptr, 100000000ULL, rng, stats, seconds, t0);
    } else if (mode == "tabu") {
        Matrix start;
        if (has_init && (seed & 1) == 0) start = init_mat;
        else start.init_balanced_weight(target_w, rng);
        run_tabu(start, target_w, 100000000ULL, rng, stats, seconds, t0);
    } else if (mode == "polish") {
        Matrix start;
        if (has_init) start = init_mat;
        else start.init_balanced_weight(target_w, rng);
        run_tabu(start, target_w, 100000000ULL, rng, stats, seconds, t0);
    } else if (mode == "sym") {
        run_sym(sym, target_w, lambda, 100000000ULL, rng, stats, seconds, t0);
    } else {
        std::cerr << "Unknown mode: " << mode << "\n";
        return 2;
    }

    double wall_s = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t0)
                        .count();

    if (stats.solved) {
        if (stats.best_mat.full_k44() != 0 || stats.best_mat.weight < target_w) {
            std::cerr << "INTERNAL ERROR: solved flag set on invalid matrix\n";
            return 3;
        }
        if (!out_path.empty()) {
            std::ofstream out(out_path);
            out << stats.best_mat.to_string();
        } else {
            std::cout << stats.best_mat.to_string();
        }
    }

    std::cerr << "{\"problem\":\"z18_4\",\"target\":" << target_w
              << ",\"seed\":" << seed
              << ",\"mode\":\"" << mode << "\""
              << ",\"sym\":\"" << (mode == "sym" ? sym : "") << "\""
              << ",\"lambda\":" << lambda
              << ",\"steps\":" << stats.steps
              << ",\"best_k44\":" << stats.best_k44
              << ",\"best_weight\":" << stats.best_weight
              << ",\"solved\":" << (stats.solved ? "true" : "false")
              << ",\"wall_s\":" << wall_s << "}\n";
    return 0;
}
