// Exact cover of 65 sites by five 13-sets. Separate the rows containing
// the distinguished site, then represent the other 64 sites by one word.
#pragma once

#include <array>
#include <bit>
#include <cstdint>
#include <vector>
#if defined(__AVX512F__) && !defined(COVER65_SCALAR)
#include <immintrin.h>
#endif

struct Cover65 {
    using U = std::uint64_t;
    // first holds 12-bit supports with the distinguished site implicit.
    // Every entry in pool has 13 bits, excluding that site.
    std::vector<U> first, pool;
    std::array<U, 5> answer{};
    U branches = 0, union_hits = 0;

    bool solve() {
        int n = int(pool.size());
        if (n < 4 || first.empty()) return false;
        next.resize(n + 8);
        rest.resize(n + 8);
        matches.resize(n);
        for (U a : first) {
            int count = disjoint(a, n);
            if (count < 4) continue;
            int r = 0, m = 0;
            // The second row covers the first unused bit. The three
            // remaining rows must avoid it, which makes the lists disjoint.
            U pivot = ~a & (a + 1);
            split(count, pivot, r, m);
            branches += r;
            if (m >= 3 && test(a, r, m)) return true;
        }
        return false;
    }

private:
    std::vector<U> next, rest, matches;

    // If the union covers the residue, still require three *disjoint*
    // rows. The union test alone is only a necessary condition.
    bool complete(U a, U b, int m) {
        ++union_hits;
        int count = 0;
        for (int i = 0; i < m; ++i)
            if (!(rest[i] & b)) matches[count++] = rest[i];
        for (int i = 2; i < count; ++i) {
            for (int j = 1; j < i; ++j) {
                if (matches[i] & matches[j]) continue;
                U pair = matches[i] | matches[j];
                for (int k = 0; k < j; ++k) {
                    if (pair & matches[k]) continue;
                    answer = {a, b, matches[i], matches[j], matches[k]};
                    return true;
                }
            }
        }
        return false;
    }

#if defined(__AVX512F__) && !defined(COVER65_SCALAR)
    int disjoint(U a, int n) {
        __m512i key = _mm512_set1_epi64(a);
        int i = 0, length = 0;
        for (; i + 8 <= n; i += 8) {
            __m512i v = _mm512_loadu_si512(pool.data() + i);
            auto keep = _mm512_testn_epi64_mask(v, key);
            _mm512_mask_compressstoreu_epi64(next.data() + length, keep, v);
            length += std::popcount(keep);
        }
        for (; i < n; ++i)
            if (!(a & pool[i])) next[length++] = pool[i];
        return length;
    }

    void split(int count, U pivot, int& r, int& m) {
        __m512i p = _mm512_set1_epi64(pivot);
        for (int i = 0; i < count; i += 8) {
            __m512i v = _mm512_loadu_si512(next.data() + i);
            auto active = __mmask8(i + 8 <= count ? 255 : (1u << (count - i)) - 1);
            auto hit = _mm512_mask_test_epi64_mask(active, v, p);
            _mm512_mask_compressstoreu_epi64(next.data() + r, hit, v);
            _mm512_mask_compressstoreu_epi64(rest.data() + m, active ^ hit, v);
            r += std::popcount(hit);
            m += std::popcount(unsigned(active ^ hit));
        }
    }

    bool test(U a, int r, int m) {
        // Accumulate the union of all compatible supports for eight
        // choices of b at once. Ignore unused lanes in the final group.
        for (int j = 0; j < r; j += 8) {
            __m512i b = _mm512_loadu_si512(next.data() + j);
            __m512i coverage = _mm512_or_si512(b, _mm512_set1_epi64(a));
            for (int k = 0; k < m; ++k) {
                __m512i v = _mm512_set1_epi64(rest[k]);
                auto keep = _mm512_testn_epi64_mask(v, b);
                coverage = _mm512_mask_or_epi64(coverage, keep, coverage, v);
            }
            unsigned hits = _mm512_cmpeq_epi64_mask(coverage, _mm512_set1_epi64(-1));
            for (; hits; hits &= hits - 1) {
                int i = j + std::countr_zero(hits);
                if (i < r && complete(a, next[i], m)) return true;
            }
        }
        return false;
    }
#else
    int disjoint(U a, int n) {
        int length = 0;
        for (int i = 0; i < n; ++i)
            if (!(a & pool[i])) next[length++] = pool[i];
        return length;
    }

    void split(int count, U pivot, int& r, int& m) {
        for (int i = 0; i < count; ++i) {
            U x = next[i];
            if (x & pivot) next[r++] = x;
            else rest[m++] = x;
        }
    }

    bool test(U a, int r, int m) {
        for (int i = 0; i < r; ++i) {
            U b = next[i], coverage = a | b;
            for (int k = 0; k < m; ++k)
                if (!(rest[k] & b)) coverage |= rest[k];
            if (coverage == ~U(0) && complete(a, b, m)) return true;
        }
        return false;
    }
#endif
};
