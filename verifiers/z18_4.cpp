#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {

constexpr int N = 18;

int64_t comb4(int k) {
    if (k < 4) return 0;
    return static_cast<int64_t>(k) * (k - 1) * (k - 2) * (k - 3) / 24;
}

bool load_matrix(std::istream& in, std::array<uint32_t, N>& rows,
                 std::array<uint32_t, N>& cols, int& weight) {
    rows.fill(0);
    cols.fill(0);
    weight = 0;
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
            if (s[c] == '1') {
                rows[r] |= (1u << c);
                cols[c] |= (1u << r);
                ++weight;
            } else if (s[c] != '0') {
                return false;
            }
        }
        ++r;
    }
    return r == N;
}

int64_t count_k44(const std::array<uint32_t, N>& lines) {
    int64_t total = 0;
    for (int a = 0; a < N; ++a) {
        uint32_t ma = lines[a];
        if (std::popcount(ma) < 4) continue;
        for (int b = a + 1; b < N; ++b) {
            uint32_t mab = ma & lines[b];
            if (std::popcount(mab) < 4) continue;
            for (int c = b + 1; c < N; ++c) {
                uint32_t mabc = mab & lines[c];
                if (std::popcount(mabc) < 4) continue;
                for (int d = c + 1; d < N; ++d) {
                    int pc = std::popcount(mabc & lines[d]);
                    if (pc >= 4) total += comb4(pc);
                }
            }
        }
    }
    return total;
}

}  // namespace

int main(int argc, char** argv) {
    int min_weight = 0;
    std::vector<std::string> files;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--min-weight" && i + 1 < argc) {
            min_weight = std::atoi(argv[++i]);
        } else {
            files.push_back(arg);
        }
    }

    auto check_stream = [&](std::istream& in, const std::string& label) -> int {
        std::array<uint32_t, N> rows{}, cols{};
        int weight = 0;
        if (!load_matrix(in, rows, cols, weight)) {
            std::cerr << "FAIL " << label << ": invalid 18x18 binary matrix\n";
            return 1;
        }
        int64_t kr = count_k44(rows);
        int64_t kc = count_k44(cols);
        if (kr != kc) {
            std::cerr << "INTERNAL ERROR " << label << ": kr=" << kr << " kc=" << kc << "\n";
            return 2;
        }
        if (kr != 0) {
            std::cerr << "FAIL " << label << ": weight=" << weight << " k44=" << kr << "\n";
            return 1;
        }
        if (weight < min_weight) {
            std::cerr << "FAIL " << label << ": weight=" << weight
                      << " < min_weight=" << min_weight << "\n";
            return 1;
        }
        std::cout << "PASS " << label << ": 18x18 K44-free, weight=" << weight << "\n";
        return 0;
    };

    if (files.empty()) {
        return check_stream(std::cin, "<stdin>");
    }
    for (const auto& f : files) {
        std::ifstream in(f);
        if (!in) {
            std::cerr << "FAIL " << f << ": cannot open\n";
            return 1;
        }
        int rc = check_stream(in, f);
        if (rc != 0) return rc;
    }
    return 0;
}
