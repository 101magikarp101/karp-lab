// Find a sixteen-colouring after deleting zero in Z/207.
// Input is the checked 493-row library. G denotes a singleton at zero.
#include "reflect_rows207.hpp"
#include <bit>
#include <ctime>
#include <random>
#ifdef __AVX512F__
#include <immintrin.h>
#endif

namespace {
std::mt19937_64 rng;
Mask dist[n][n];
int point[13], sites[64];
// The first sign is arbitrary by negation. For the extension test
// depth starts at one with point[0] already set to zero.
bool sign_row(Small rest, int depth, Mask used) {
    if (!rest) return true;
    int x = sites[std::countr_zero(rest)];
    for (int z : {x, n-x}) {
        Mask next = used;
        int i = 0;
        for (; i < depth; ++i) {
            Mask d = dist[z][point[i]];
            if (next & d) break;
            next |= d;
        }
        point[depth] = z;
        if (i == depth && sign_row(rest & (rest-1), depth+1, next))
            return true;
        if (!depth) break;
    }
    return false;
}

// Keep only masks disjoint from a. Destination capacity >= count
// allows the packed vector store to write unused trailing slots.
int filter(const Small *src, int count, Small *dst, Small a) {
    int i = 0, m = 0;
#ifdef __AVX512F__
    __m512i t = _mm512_set1_epi64(a);
    for (; i+8 <= count; i+=8) {
        __m512i b = _mm512_loadu_si512(src+i);
        unsigned ok = _mm512_testn_epi64_mask(t,b);
        _mm512_storeu_si512(dst+m, _mm512_maskz_compress_epi64(ok,b));
        m += std::popcount(ok);
    }
#endif
    for (; i < count; ++i) {
        dst[m] = src[i];
        m += !(a & src[i]);
    }
    return m;
}
Small tested = 0;
// Relabel the 64 remaining pairs and visit increasing quadruples
// of disjoint rows. Each leaves twelve pairs to split into two classes.
bool tail(const std::vector<int>& pool, Mask used) {
    Small code[104]{};
    int free = 0;
    for (int i=1; i<=103; ++i) if (!(used >> i & 1)) {
        sites[free] = i;
        code[i] = Small(1) << free++;
    }
    if (free != 64) throw std::logic_error("wrong tail size");
    std::vector<int> live;
    std::vector<Small> rows;
    for (int i : pool) if (!(masks[i] & used)) {
        Small row = 0;
        for (int s : {0,64})
            for (Small m = masks[i] >> s; m; m &= m-1)
                row |= code[s+std::countr_zero(m)];
        rows.push_back(row);
        live.push_back(i);
    }
    int size = int(rows.size());
    std::vector<Small> second(size), third(size);
    for (int i=0; i<size; ++i) {
        Small a = rows[i];
        int u = filter(rows.data()+i+1, size-i-1, second.data(), a);
        for (int j=0; j<u; ++j) {
            Small b = second[j];
            int v = filter(second.data()+j+1, u-j-1, third.data(), b);
            for (int k=0; k<v; ++k) for (int l=k+1; l<v; ++l) {
                Small c = third[k], d = third[l];
                if (c & d) continue;
                ++tested;
                Small rest = ~(a|b|c|d);
                if (!sign_row(rest,0,0)) continue;
                int p = 3;
                for (Small r : {a,b,c,d}) {
                    auto index = std::find(rows.begin(), rows.end(), r)-rows.begin();
                    put(lifts[live.at(index)],p++);
                }
                for (int h=0; h<12; ++h) {
                    word[point[h]] = 'E';
                    word[n-point[h]] = 'F';
                }
                point[0] = 0;
                if (sign_row(rest,1,0)) {
                    for (int h=1; h<=12; ++h) {
                        word[point[h]] = 'E';
                        word[n-point[h]] = 'F';
                    }
                    word[0] = 'E';
                } else word[0] = 'G';
                return true;
            }
        }
    }
    return false;
}
}
int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("usage: punctured207 seed trials");
    auto seed = std::stoull(argv[1]);
    int limit = std::stoi(argv[2]), done = 0;
    if (limit < 1) throw std::runtime_error("bad trial count");
    rng.seed(seed);
    read();
    if (masks.size() != 3774408) throw std::runtime_error("expected full library");
    for (int i=0; i<n; ++i) for (int j=0; j<n; ++j)
        dist[i][j] = site((i+n-j)%n);
    bool found = false;
    while (done < limit && !found) {
        word.assign(n,'.');
        int a = rng()%masks.size(), b;
        int tries = 0;
        do {
            if (++tries > 100000) throw std::runtime_error("no second row");
            b = rng()%masks.size();
        } while (masks[a]&masks[b]);
        Mask used = put(lifts[a],0) | put(lifts[b],1);
        auto prefix = word;
        std::vector<int> pool;
        for (int i=0; i<int(masks.size()); ++i)
            if (!(masks[i]&used)) pool.push_back(i);
        if (pool.size() < 512) throw std::runtime_error("small pool");
        for (int j=0; j<512 && done<limit; ++j) {
            std::swap(pool[j],pool[j + rng()%(pool.size()-j)]);
            word = prefix;
            Mask m = used | put(lifts[pool[j]],2);
            ++done;
            if (tail(pool,m)) {
                found = true;
                std::cout << "cyclic\t207\t" << (word[0]=='G'?17:16) << "\t0\t" << word << '\n';
                break;
            }
        }
    }
    std::cerr << "seed " << seed << " trials " << done << " tested " << tested
              << " found " << found << " cpu " << double(clock())/CLOCKS_PER_SEC << '\n';
}
catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
