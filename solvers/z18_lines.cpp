// Exact three- or four-line redistribution at fixed weight and fixed outside column sums.
#define main pair_search_main
#include "z18_pair_A.cpp"
#undef main
#include <string_view>
#include <cstdint>

namespace {
constexpr int order = 18;

template<int size>
struct Block {
    int width;
    Word common;
    std::vector<Word> sites;
    std::vector<int> occupancy;
    std::vector<int> singles, pairs, triplets;
    std::array<Word, size> original{}, winner{};
    std::array<Word, size> partial{};
    std::array<int, size> degrees{};
    int minimum, maximum, best;
    bool skip_permutations = false, changed = false;
    std::array<Word, size> sorted_original{};
    std::uint64_t nodes = 0, limit = UINT64_MAX;
    bool interrupted = false;

    Block(const Grid& a, const std::array<int, size>& lines, int min_degree, int max_degree,
          const std::vector<unsigned char>* weights = nullptr)
        : minimum(min_degree), maximum(max_degree) {
        std::array<Word, order> encoded{};
        Word domain = 0, fixed = (1u << order) - 1;
        common = fixed;
        for (int row : lines) {
            common &= a[row];
            domain |= a[row];
            fixed &= ~(1u << row);
        }
        for (int j = 0; j < order; ++j) {
            Word bit = 1u << j;
            int n = 0;
            for (int row : lines) n += bool(a[row] & bit);
            if (n > 0 && n < size) {
                encoded[j] = 1u << sites.size();
                sites.push_back(bit);
                occupancy.push_back(n);
            }
        }
        width = int(sites.size());
        for (int i = 0; i < size; ++i) {
            for (int j = 0; j < order; ++j)
                if (a[lines[i]] >> j & 1) original[i] |= encoded[j];
            degrees[i] = std::popcount(common);
        }

        Grid transposed = transpose(a);
        singles.resize(1u << width);
        pairs.resize(1u << width);
        if constexpr (size == 4) triplets.resize(1u << width);
        for (int d = 3; d < order; ++d) if (domain >> d & 1)
            for (int c = 2; c < d; ++c) if (domain >> c & 1)
                for (int b = 1; b < c; ++b) if (domain >> b & 1)
                    for (int x = 0; x < b; ++x) if (domain >> x & 1) {
                        int n = std::popcount(fixed & transposed[x] & transposed[b]
                                              & transposed[c] & transposed[d]);
                        Word key = encoded[x] | encoded[b] | encoded[c] | encoded[d];
                        Word quad = (1u << x) | (1u << b) | (1u << c) | (1u << d);
                        int weight = weights ? (*weights)[quad] : 1;
                        if constexpr (size == 4) triplets[key] += n * weight;
                        pairs[key] += n * (n - 1) / 2 * weight;
                        singles[key] += n * (n - 1) * (n - 2) / 6 * weight;
                    }
        // Subset sums turn quadruple weights into constant-time scores.
        for (Word bit = 1; bit < singles.size(); bit <<= 1)
            for (Word base = 0; base < singles.size(); base += 2 * bit) {
                for (Word i = base; i < base + bit; ++i) singles[i + bit] += singles[i];
                for (Word i = base; i < base + bit; ++i) pairs[i + bit] += pairs[i];
                if constexpr (size == 4)
                    for (Word i = base; i < base + bit; ++i) triplets[i + bit] += triplets[i];
            }
        best = score(original);
        winner = original;
        sorted_original = original;
        std::sort(sorted_original.begin(), sorted_original.end());
    }

    int score(const std::array<Word, size>& p) const {
        int result = singles[p[0]] + singles[p[1]] + singles[p[2]]
                   + pairs[p[0]&p[1]] + pairs[p[0]&p[2]] + pairs[p[1]&p[2]];
        if constexpr (size == 4) {
            result += singles[p[3]] + pairs[p[0]&p[3]] + pairs[p[1]&p[3]] + pairs[p[2]&p[3]];
            result += triplets[p[0]&p[1]&p[2]] + triplets[p[0]&p[1]&p[3]]
                    + triplets[p[0]&p[2]&p[3]] + triplets[p[1]&p[2]&p[3]];
        }
        return result;
    }

    void visit(int depth, int lower) {
        if (nodes == limit) {
            interrupted = true;
            return;
        }
        ++nodes;
        if (lower >= best) return;
        for (int degree : degrees)
            if (degree > maximum || degree + width - depth < minimum) return;
        if (depth == width) {
            if (skip_permutations) {
                auto sorted = partial;
                std::sort(sorted.begin(), sorted.end());
                if (sorted == sorted_original) return;
            }
            best = lower;
            winner = partial;
            changed = true;
            return;
        }

        struct Choice { int bound; Word lines; };
        std::array<Choice, 6> options{};
        int count = 0;
        Word bit = 1u << depth;
        auto apply = [&](Word lines, bool place) {
            for (; lines; lines &= lines - 1) {
                int row = std::countr_zero(lines);
                partial[row] ^= bit;
                degrees[row] += place ? 1 : -1;
            }
        };
        for (Word lines = 1; lines < 1u << size; ++lines) {
            if (std::popcount(lines) != occupancy[depth]) continue;
            apply(lines, true);
            int bound = score(partial);
            if (bound < best) options[count++] = {bound, lines};
            apply(lines, false);
            // Relabeling the selected rows makes the first choice arbitrary.
            if (depth == 0) break;
        }
        for (int i = 1; i < count; ++i)
            for (int j = i; j > 0 && options[j].bound < options[j-1].bound; --j)
                std::swap(options[j], options[j-1]);
        for (int i = 0; i < count && options[i].bound < best && !interrupted; ++i) {
            apply(options[i].lines, true);
            visit(depth + 1, options[i].bound);
            apply(options[i].lines, false);
        }
    }

    void write(Grid& a, const std::array<int, size>& lines) const {
        for (int i = 0; i < size; ++i) {
            Word row = common;
            for (Word m = winner[i]; m; m &= m - 1) row |= sites[std::countr_zero(m)];
            a[lines[i]] = row;
        }
    }
};

Grid read(const char* path) {
    std::ifstream input(path);
    Grid a{};
    int weight = 0;
    for (auto& row : a) {
        std::string line;
        if (!(input >> line) || line.size() != order
            || line.find_first_not_of("01") != std::string::npos)
            throw std::invalid_argument("expected an 18 by 18 binary matrix");
        for (int j = 0; j < order; ++j) row |= Word(line[j] == '1') << j;
        weight += std::popcount(row);
    }
    std::string extra;
    if ((input >> extra) || weight != 197) throw std::invalid_argument("expected weight 197");
    return a;
}

template<int size>
void walk(Grid a, std::mt19937& rng, int passes, int minimum, const std::string& out) {
    Grid elite = a;
    int energy = count44(a), best = energy;
    std::uint64_t nodes = 0, moved = 0;
    for (int pass = 0; pass < passes && best; ++pass) {
        a = elite;
        energy = best;
        for (int step = 0; step < 4000 && best; ++step) {
            if (rng() & 1) a = transpose(a);
            std::array<int, size> lines{};
            for (int i = 0; i < size; ++i) {
                do { lines[i] = rng() % order; }
                while (std::find(lines.begin(), lines.begin() + i, lines[i]) != lines.begin() + i);
            }
            Block<size> block(a, lines, minimum, order);
            int old = block.best;
            block.skip_permutations = true;
            block.best = old + 4;
            block.visit(0, block.score(block.partial));
            nodes += block.nodes;
            if (!block.changed) continue;
            int delta = block.best - old;
            double temperature = 0.85 * std::pow(0.13, step / 3999.0);
            if (delta > 0 && (rng() + .5) / 4294967296.0 > std::exp(-delta / temperature))
                continue;
            ++moved;
            energy += delta;
            block.write(a, lines);
            if (energy < best) {
                best = energy;
                elite = a;
                save(a, out, best);
            }
        }
        if (count44(a) != energy) throw std::logic_error("inconsistent block score");
        if ((pass + 1) % 10 == 0 || pass + 1 == passes || !best)
            std::cout << "pass " << pass + 1 << " best " << best << " moves "
                      << moved << " nodes " << nodes << std::endl;
    }
}


void increase_weights(const Grid& a, std::vector<unsigned char>& weights) {
    // The transpose gives the row support of each column quartet.
    Grid t = transpose(a);
    for (int d = 3; d < order; ++d)
        for (int c = 2; c < d; ++c)
            for (int b = 1; b < c; ++b)
                for (int x = 0; x < b; ++x)
                    if (std::popcount(t[x] & t[b] & t[c] & t[d]) >= 4) {
                        auto& weight = weights[(1u << x) | (1u << b) | (1u << c) | (1u << d)];
                        weight = std::min(10, weight + 1);
                    }
}

template<int size>
void guided(Grid a, std::mt19937& rng, int passes, int minimum, const std::string& out,
            std::uint64_t node_limit) {
    Grid elite = a;
    int best = count44(a);
    std::uint64_t nodes = 0, moves = 0, limited = 0;
    for (int pass = 0; pass < passes && best; ++pass) {
        a = elite;
        std::vector<unsigned char> weights(1u << order, 1);
        for (int step = 0; step < (size == 3 ? 4000 : 800) && best; ++step) {
            if (step % 128 == 0) {
                a = transpose(a);
                std::fill(weights.begin(), weights.end(), 1);
            }
            if (step % 16 == 0) increase_weights(a, weights);
            std::array<int, size> lines{};
            for (int i = 0; i < size; ++i) {
                do { lines[i] = rng() % order; }
                while (std::find(lines.begin(), lines.begin() + i, lines[i]) != lines.begin() + i);
            }
            Block<size> block(a, lines, minimum, order, &weights);
            block.limit = node_limit;
            block.visit(0, block.score(block.partial));
            nodes += block.nodes;
            limited += block.interrupted;
            if (!block.changed) continue;
            ++moves;
            block.write(a, lines);
            int energy = count44(a);
            if (energy < best) {
                best = energy;
                elite = a;
                save(a, out, best);
            }
        }
        if ((pass + 1) % 5 == 0 || pass + 1 == passes || !best)
            std::cout << "pass " << pass + 1 << " best " << best << " moves " << moves
                      << " nodes " << nodes << " cutoffs " << limited << std::endl;
    }
}

}

template<int size>
void sweep(Grid a, std::mt19937& rng, int passes, int minimum, const std::string& out,
           unsigned focus, std::uint64_t node_limit) {
    int score = count44(a);
    std::vector<std::array<int, size>> blocks;
    std::array<int, size> indices{};
    auto generate = [&](auto&& self, int left, int bound) -> void {
        if (left == 0) {
            blocks.push_back(indices);
            return;
        }
        for (int i = left - 1; i < bound; ++i) {
            indices[left - 1] = i;
            self(self, left - 1, i);
        }
    };
    generate(generate, size, order);
    std::uint64_t visited = 0, nodes = 0, limited = 0;
    for (int pass = 0; pass < passes && score; ++pass) {
        int before = score;
        for (int side = 0; side < 2 && score; ++side) {
            std::shuffle(blocks.begin(), blocks.end(), rng);
            if (focus && focus < blocks.size()) {
                std::vector<std::pair<Word, int>> defects;
                for (int i = 0; i < order; ++i)
                    for (int j = 0; j < i; ++j)
                        for (int k = 0; k < j; ++k)
                            for (int l = 0; l < k; ++l) {
                                int n = cost[std::popcount(a[i]&a[j]&a[k]&a[l])];
                                if (n) defects.push_back({(1u<<i)|(1u<<j)|(1u<<k)|(1u<<l), n});
                            }
                auto hit = [&](const std::array<int,size>& block) {
                    Word m = 0;
                    for (int i : block) m |= 1u << i;
                    int total = 0;
                    for (auto [defect, n] : defects) if (defect & m) total += n;
                    return total;
                };
                std::stable_sort(blocks.begin(), blocks.end(),
                                 [&](const auto& left, const auto& right) { return hit(left) > hit(right); });
            }
            unsigned count = focus ? std::min(focus, unsigned(blocks.size())) : blocks.size();
            for (unsigned b = 0; b < count; ++b) {
                const auto& lines = blocks[b];
                Block<size> block(a, lines, minimum, order);
                block.limit = node_limit;
                int old = block.best;
                block.visit(0, block.score(block.partial));
                ++visited;
                nodes += block.nodes;
                limited += block.interrupted;
                if (block.best >= old) continue;
                score += block.best - old;
                block.write(a, lines);
                save(a, out, score);
                if (!score) break;
            }
            a = transpose(a);
        }
        std::cout << "sweep " << pass << " best " << score << " blocks "
                  << visited << " nodes " << nodes << " cutoffs " << limited << std::endl;
        if (score == before) break;
    }
}

int main(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "usage: z18_lines input seed passes minimum-degree output [--walk] [--four]"
                     " [--guided] [--focus N] [--node-limit N]\n";
        return 2;
    }
    Grid a = read(argv[1]);
    std::mt19937 rng(std::stoul(argv[2]));
    int passes = std::stoi(argv[3]), minimum = std::stoi(argv[4]);
    if (passes < 1 || minimum < 0 || minimum > 10) return 2;
    bool random_walk = false, four = false, penalize = false;
    unsigned focus = 0;
    std::uint64_t bound = UINT64_MAX;
    for (int i = 6; i < argc; ++i) {
        std::string_view arg(argv[i]);
        if (arg == "--walk") random_walk = true;
        else if (arg == "--four") four = true;
        else if (arg == "--guided") penalize = true;
        else if (arg == "--focus" && i + 1 < argc) focus = std::stoul(argv[++i]);
        else if (arg == "--node-limit" && i + 1 < argc) bound = std::stoull(argv[++i]);
        else return 2;
    }
    if ((random_walk && (penalize || focus || bound != UINT64_MAX)) || (penalize && focus)) return 2;
    if (four && penalize) guided<4>(a, rng, passes, minimum, argv[5], bound);
    else if (penalize) guided<3>(a, rng, passes, minimum, argv[5], bound);
    else if (four && random_walk) walk<4>(a, rng, passes, minimum, argv[5]);
    else if (four) sweep<4>(a, rng, passes, minimum, argv[5], focus, bound);
    else if (random_walk) walk<3>(a, rng, passes, minimum, argv[5]);
    else sweep<3>(a, rng, passes, minimum, argv[5], focus, bound);
}
