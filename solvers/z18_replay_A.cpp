// Reproduce an unrestricted PT near miss by sweep count, without
// changing the original solver's solution-only output convention.
#define main original_z18_main
#include "z18_4.cpp"
#undef main

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: replay seed proposals > trial.txt\n";
        return 2;
    }
    Rng rng(std::stoull(argv[1]));
    auto proposals = std::stoull(argv[2]);
    constexpr int per_sweep = 14 * 250;
    if (proposals == 0 || proposals % per_sweep) return 2;
    SearchStats stats;
    run_pt(197, nullptr, proposals / per_sweep, rng, stats, 1e12,
           std::chrono::steady_clock::now());
    if (stats.best_mat.full_k44() != stats.best_k44 || stats.best_mat.weight != 197)
        return 3;
    std::cerr << stats.steps << " proposals, " << stats.best_k44 << " K44\n";
    std::cout << stats.best_mat.to_string();
}
