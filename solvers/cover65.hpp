// Exact cover of 65 sites by five 13-sets. Separate the rows containing
// the distinguished site, then represent the other 64 sites by one word.
#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <vector>
#if (defined(__AVX512F__) || (defined(__AVX2__) && defined(__BMI2__))) && !defined(COVER65_SCALAR)
#include <immintrin.h>
#endif

struct Cover65 {
    using U = std::uint64_t;
    // first holds 12-bit supports with the distinguished site implicit.
    // Every entry in pool has 13 bits, excluding that site.
    std::vector<U> first, pool;
    std::array<U, 5> answer{};
    U branches = 0, union_hits = 0;
    bool rare = false;

    // The 52 remaining sites occur in count/4 rows on average. Try
    // a low frequency bucket, then a wider one. Any uncovered site
    // is a valid pivot. The thresholds only affect search order.
    static U rare_pivot(U a, const U* rows, int count) {
        int cut = std::max(1, count/4 - 13);
        if (cut > 245) return ~a & (a + 1);
        U first = 0, second = 0;
#if defined(__AVX512VBMI__) && defined(__AVX512BITALG__) && defined(__AVX512BW__) && defined(__GFNI__) && !defined(COVER65_SCALAR)
        // Transpose the bytes in each block of eight rows. Within each
        // word, transpose its eight-by-eight bits and count each column.
        // Saturation at 255 is safe since both thresholds are at most 250.
        alignas(64) static constexpr auto order = [] {
            std::array<unsigned char,64> bytes{};
            for (int i = 0; i < 64; ++i) bytes[i] = (i%8)*8 + i/8;
            return bytes;
        }();
        auto perm = _mm512_load_si512(order.data());
        auto basis = _mm512_set1_epi64(0x8040201008040201ULL);
        auto counts = _mm512_setzero_si512();
        auto accumulate = [&](__m512i v) {
            auto tile = _mm512_permutexvar_epi8(perm, v);
            auto columns = _mm512_gf2p8affine_epi64_epi8(basis, tile, 0);
            counts = _mm512_adds_epu8(counts, _mm512_popcnt_epi8(columns));
        };
        int i = 0;
        for (; i+8 <= count; i += 8) accumulate(_mm512_loadu_si512(rows+i));
        if (i < count)
            accumulate(_mm512_maskz_loadu_epi64((1u << (count-i))-1, rows+i));
        first = _mm512_cmple_epu8_mask(counts, _mm512_set1_epi8(cut));
        second = _mm512_cmple_epu8_mask(counts, _mm512_set1_epi8(cut+5));
#else
        // cut <= 245 implies count <= 1035 < 2^11, so 11 bit-planes never overflow.
        auto csa = [](U& s, U& c, U x, U y, U z) {
            U u = x ^ y;
            s = u ^ z;
            c = (x & y) | (u & z);
        };
        U p[11]{};
        auto ripple = [&](int start, U carry) {
            for (int b = start; carry; ++b) {
                U next = p[b] & carry;
                p[b] ^= carry;
                carry = next;
            }
        };
        int i = 0;
        for (; i + 16 <= count; i += 16) {
            U c0[8], c1[4], c2[2], c3;
            for (int k = 0; k < 8; ++k)
                csa(p[0], c0[k], p[0], rows[i + 2*k], rows[i + 2*k + 1]);
            for (int k = 0; k < 4; ++k)
                csa(p[1], c1[k], p[1], c0[2*k], c0[2*k + 1]);
            for (int k = 0; k < 2; ++k)
                csa(p[2], c2[k], p[2], c1[2*k], c1[2*k + 1]);
            csa(p[3], c3, p[3], c2[0], c2[1]);
            ripple(4, c3);
        }
        for (; i + 2 <= count; i += 2) {
            U c0;
            csa(p[0], c0, p[0], rows[i], rows[i + 1]);
            ripple(1, c0);
        }
        if (i < count) ripple(0, rows[i]);
        auto le_mask = [&](int t) {
            U le = ~U(0);
            for (int b = 0; b < 11; ++b) {
                if ((t >> b) & 1) le |= ~p[b];
                else              le &= ~p[b];
            }
            return le;
        };
        first = le_mask(cut);
        second = le_mask(cut + 5);
#endif
        U choices = ~a & first;
        if (!choices) choices = ~a & second;
        if (!choices) choices = ~a;
        return choices & -choices;
    }

    bool solve() {
        int n = int(pool.size());
        if (n < 4 || first.empty()) return false;
#if defined(__AVX2__) && defined(__BMI2__) && !defined(__AVX512F__) && !defined(COVER65_SCALAR)
        return solve_avx2(n);
#else
        // Padding allows full-vector stores after register compression.
        // Only the prefix counted by popcount is ever used as live data.
        rest.resize(n + 8);
        matches.resize(n);
#if defined(__AVX512F__) && !defined(COVER65_SCALAR)
#if defined(__AVX512VBMI2__) && defined(__AVX512BW__) && defined(__AVX2__)
        // Each stored pool index fits in 16 bits, including at n = 65536.
        if (n >= 512 && n <= 65536 &&
            std::all_of(first.begin(), first.end(), [](U a){ return std::popcount(a)==12; }))
            return indexed(n);
#endif
        // Scan the same pool for several first rows at a time.
        constexpr int width = 5;
        next.resize(width * (n + 8));
        std::size_t i = 0;
        for (; i + width <= first.size(); i += width)
            if (batch<width>(first.data() + i, n)) return true;
        for (; i < first.size(); ++i)
            if (batch<1>(first.data() + i, n)) return true;
#else
        next.resize(n + 8);
        for (U a : first) {
            int count = disjoint(a, n);
            if (count < 4) continue;
            int r = 0, m = 0;
            U pivot = rare ? rare_pivot(a, next.data(), count) : ~a & (a + 1);
            split(count, pivot, r, m);
            branches += r;
            if (m >= 3 && test(a, r, m)) return true;
        }
#endif
        return false;
#endif
    }

private:
    std::vector<U> next, rest, matches;
#if defined(__AVX2__) && defined(__BMI2__) && !defined(__AVX512F__) && !defined(COVER65_SCALAR)
    std::vector<U> pconf64;
#endif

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
#if defined(__AVX512VBMI2__) && defined(__AVX512BW__) && defined(__AVX2__)
    // Bit i in a site column means pool[i] uses that site. Set the
    // padding bits in all columns so no invalid index can be gathered.
    bool indexed(int n) {
        int stride = ((n+511)/512)*8;
        std::vector<U> table(64*stride), available(stride);
        for (int i=0; i<n; ++i) {
            U bit = U(1) << (i%64);
            for (U x=pool[i]; x; x &= x-1)
                table[std::countr_zero(x)*stride + i/64] |= bit;
        }
        for (int i=0; i<64; ++i) {
            auto col = table.data() + i*stride;
            if (n%64) col[n/64] |= ~U(0) << (n%64);
            std::fill(col+(n+63)/64, col+stride, ~U(0));
        }

        next.resize(n+8);
        std::vector<std::uint16_t> indices(n+32), sequence(stride*64);
        for (int i=0; i<stride*64; ++i) sequence[i] = std::uint16_t(i);
        for (U a : first) {
            const U* col[12];
            int p = 0;
            for (U x=a; x; x &= x-1)
                col[p++] = table.data() + std::countr_zero(x)*stride;
            for (int i=0; i<stride; i+=8) {
                __m512i bad = _mm512_loadu_si512(col[0]+i);
                for (int j=1; j<12; ++j)
                    bad = _mm512_or_si512(bad, _mm512_loadu_si512(col[j]+i));
                _mm512_storeu_si512(available.data()+i, _mm512_xor_si512(bad,_mm512_set1_epi64(-1)));
            }
            // Each store writes 32 lanes. Every entry, including
            // scratch space read by a partial gather, is either a
            // valid index or zero. Only count rows are used below.
            int count = 0;
            for (int k=0; k<stride; ++k) {
                for (int h : {0,32}) {
                    unsigned bits = unsigned(available[k] >> h);
                    auto pos = _mm512_loadu_si512(sequence.data()+k*64+h);
                    _mm512_storeu_si512(indices.data()+count, _mm512_maskz_compress_epi16(bits,pos));
                    count += std::popcount(bits);
                }
            }
            if (count < 4) continue;
            for (int x=0; x<count; x+=8) {
                auto pos = _mm_loadu_si128(reinterpret_cast<const __m128i*>(indices.data()+x));
                auto j = _mm256_cvtepu16_epi32(pos);
                auto v = _mm512_mask_i32gather_epi64(_mm512_setzero_si512(),255,j,pool.data(),8);
                _mm512_storeu_si512(next.data()+x,v);
            }
            int r = 0, m = 0;
            U pivot = rare ? rare_pivot(a,next.data(),count) : ~a & (a+1);
            split(next.data(),count,pivot,r,m);
            branches += r;
            if (m >= 3 && test(a,r,m)) return true;
        }
        return false;
    }
#endif

    template<int W>
    bool batch(const U* lead, int n) {
        __m512i key[W];
        U* rows[W];
        int count[W]{};
        for (int j = 0; j < W; ++j) {
            key[j] = _mm512_set1_epi64(lead[j]);
            rows[j] = next.data() + j * (n + 8);
        }
        int i = 0;
        for (; i + 8 <= n; i += 8) {
            __m512i v = _mm512_loadu_si512(pool.data() + i);
            for (int j = 0; j < W; ++j) {
                auto keep = _mm512_testn_epi64_mask(v, key[j]);
                _mm512_storeu_si512(rows[j] + count[j], _mm512_maskz_compress_epi64(keep, v));
                count[j] += std::popcount(keep);
            }
        }
        // Preserve the original order of both first and second choices.
        for (int j = 0; j < W; ++j) {
            U a = lead[j];
            for (int k = i; k < n; ++k)
                if (!(a & pool[k])) rows[j][count[j]++] = pool[k];
            if (count[j] < 4) continue;
            int r = 0, m = 0;
            U pivot = rare ? rare_pivot(a, rows[j], count[j]) : ~a & (a + 1);
            split(rows[j], count[j], pivot, r, m);
            branches += r;
            if (m >= 3 && test(a, r, m)) return true;
        }
        return false;
    }

    void split(const U* from, int count, U pivot, int& r, int& m) {
        __m512i p = _mm512_set1_epi64(pivot);
        for (int i = 0; i < count; i += 8) {
            __m512i v = _mm512_loadu_si512(from + i);
            auto active = __mmask8(i + 8 <= count ? 255 : (1u << (count - i)) - 1);
            auto hit = _mm512_mask_test_epi64_mask(active, v, p);
            // Output goes in the first slice, which may also be the
            // input. Since r <= i, no store reaches an unread block.
            // Eight padding words keep the next slice untouched.
            _mm512_storeu_si512(next.data() + r, _mm512_maskz_compress_epi64(hit, v));
            _mm512_storeu_si512(rest.data() + m, _mm512_maskz_compress_epi64(active ^ hit, v));
            r += std::popcount(hit);
            m += std::popcount(unsigned(active ^ hit));
        }
    }

    // Share one scan of the remaining candidates between several
    // groups of eight second rows. Inspect successful lanes in order.
    template<int W>
    bool unions(U a, int r, int m, int start = 0) {
        __m512i b[W], coverage[W];
        for (int j = 0; j < W; ++j) {
            b[j] = _mm512_loadu_si512(next.data() + start + 8*j);
            coverage[j] = _mm512_or_si512(b[j], _mm512_set1_epi64(a));
        }
        for (int k = 0; k < m; ++k) {
            auto v = _mm512_set1_epi64(rest[k]);
            for (int j = 0; j < W; ++j) {
                auto keep = _mm512_testn_epi64_mask(v, b[j]);
                coverage[j] = _mm512_mask_or_epi64(coverage[j], keep, coverage[j], v);
            }
        }
        for (int j = 0; j < W; ++j) {
            unsigned hits = _mm512_cmpeq_epi64_mask(coverage[j], _mm512_set1_epi64(-1));
            for (; hits; hits &= hits - 1) {
                int i = start + 8*j + std::countr_zero(hits);
                if (i < r && complete(a, next[i], m)) return true;
            }
        }
        return false;
    }

    bool test(U a, int r, int m) {
        switch ((r+7)/8) {
            case 4: return unions<4>(a,r,m);
            case 5: return unions<5>(a,r,m);
            case 6: return unions<6>(a,r,m);
            case 7: return unions<7>(a,r,m);
            case 8: return unions<8>(a,r,m);
            case 9: return unions<9>(a,r,m);
            case 10: return unions<10>(a,r,m);
        }
        for (int j = 0; j < r; j += 8)
            if (unions<1>(a,r,m,j)) return true;
        return false;
    }
#elif defined(__AVX2__) && defined(__BMI2__) && !defined(COVER65_SCALAR)
    bool solve_avx2(int n) {
        next.resize(n + 20);
        rest.resize(n + 8);
        matches.resize(n);
        int chunks = (n + 255) >> 8;
        // Chunk-major layout keeps all 64 site masks for one 256-row chunk in 2 KiB.
        pconf64.assign(chunks * 64 * 4, 0);
        for (int i = 0; i < n; ++i) {
            int c = i >> 8;
            int w = (i >> 6) & 3;
            U bit = U(1) << (i & 63);
            U* cbase = pconf64.data() + (c * 64) * 4 + w;
            for (U x = pool[i]; x; x &= x - 1)
                cbase[std::countr_zero(x) * 4] |= bit;
        }
        alignas(32) U tail_arr[4]{};
        int rem_n = n - ((chunks - 1) << 8);
        for (int w = 0; w < 4; ++w) {
            int left = rem_n - w * 64;
            tail_arr[w] = left >= 64 ? ~U(0) : (left > 0 ? (U(1) << left) - 1 : 0);
        }
        __m256i last_valid = _mm256_load_si256(reinterpret_cast<const __m256i*>(tail_arr));
        __m256i all_ones = _mm256_set1_epi64x(-1);
        const __m256i* pconf = reinterpret_cast<const __m256i*>(pconf64.data());
        const U* poolp = pool.data();
        U* nextp = next.data();
        U* restp = rest.data();

        for (U a : first) {
            int bits[64];
            int nb = 0;
            for (U x = a; x; x &= x - 1) bits[nb++] = std::countr_zero(x);
            int r = 0, m = 0;
            U cov_a = a;
            if (!rare) {
                U pivot = ~a & (a + 1);
                for (int c = 0; c < chunks; ++c) {
                    const __m256i* pc = pconf + c * 64;
                    __m256i bad = nb ? _mm256_loadu_si256(pc + bits[0])
                                     : _mm256_setzero_si256();
                    for (int t = 1; t < nb; ++t)
                        bad = _mm256_or_si256(bad, _mm256_loadu_si256(pc + bits[t]));
                    __m256i valid = (c + 1 == chunks) ? last_valid : all_ones;
                    __m256i good = _mm256_andnot_si256(bad, valid);
                    if (_mm256_testz_si256(good, good)) continue;
                    alignas(32) U gw[4];
                    _mm256_store_si256(reinterpret_cast<__m256i*>(gw), good);
                    int base = c << 8;
                    for (int w = 0; w < 4; ++w) {
                        const U* pw = poolp + base + (w << 6);
                        for (U gm = gw[w]; gm; gm &= gm - 1) {
                            U row = pw[std::countr_zero(gm)];
                            cov_a |= row;
                            nextp[r] = row;
                            restp[m] = row;
                            int hit = (row & pivot) != 0;
                            r += hit;
                            m += hit ^ 1;
                        }
                    }
                }
            } else {
                for (int c = 0; c < chunks; ++c) {
                    const __m256i* pc = pconf + c * 64;
                    __m256i bad = nb ? _mm256_loadu_si256(pc + bits[0])
                                     : _mm256_setzero_si256();
                    for (int t = 1; t < nb; ++t)
                        bad = _mm256_or_si256(bad, _mm256_loadu_si256(pc + bits[t]));
                    __m256i valid = (c + 1 == chunks) ? last_valid : all_ones;
                    __m256i good = _mm256_andnot_si256(bad, valid);
                    if (_mm256_testz_si256(good, good)) continue;
                    alignas(32) U gw[4];
                    _mm256_store_si256(reinterpret_cast<__m256i*>(gw), good);
                    int base = c << 8;
                    for (int w = 0; w < 4; ++w) {
                        const U* pw = poolp + base + (w << 6);
                        for (U gm = gw[w]; gm; gm &= gm - 1) {
                            U row = pw[std::countr_zero(gm)];
                            cov_a |= row;
                            restp[m++] = row;
                        }
                    }
                }
                if (cov_a != ~U(0) || m < 4) continue;
                U pivot = rare_pivot(a, restp, m);
                int count = m;
                m = 0;
                for (int k = 0; k < count; ++k) {
                    U row = restp[k];
                    nextp[r] = row;
                    restp[m] = row;
                    int hit = (row & pivot) != 0;
                    r += hit;
                    m += hit ^ 1;
                }
            }
            if (cov_a != ~U(0) || r == 0 || m < 3) continue;
            branches += r;
            if (test_avx2(a, r, m)) return true;
        }
        return false;
    }

    // Share one scan of rest across up to 20 second rows (5 YMM pairs).
    template<int W>
    bool unions_avx2(U a, int r, int m, int start) {
        __m256i zero = _mm256_setzero_si256();
        __m256i ones = _mm256_set1_epi64x(-1);
        __m256i va = _mm256_set1_epi64x(a);
        __m256i b[W], c[W];
        for (int j = 0; j < W; ++j) {
            b[j] = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(next.data() + start + 4 * j));
            c[j] = _mm256_or_si256(b[j], va);
        }
        const U* rp = rest.data();
        for (int k = 0; k < m; ++k) {
            __m256i v = _mm256_set1_epi64x(rp[k]);
            for (int j = 0; j < W; ++j) {
                __m256i mask = _mm256_cmpeq_epi64(_mm256_and_si256(v, b[j]), zero);
                c[j] = _mm256_or_si256(c[j], _mm256_and_si256(v, mask));
            }
        }
        for (int j = 0; j < W; ++j) {
            unsigned h = unsigned(_mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(c[j], ones))));
            for (; h; h &= h - 1) {
                int i = start + 4 * j + std::countr_zero(h);
                if (i < r && complete(a, next[i], m)) return true;
            }
        }
        return false;
    }

    bool test_avx2(U a, int r, int m) {
        int pad = ((r + 19) / 20) * 20;
        for (int i = r; i < pad; ++i) next[i] = 0;
        int j = 0;
        for (; j + 20 <= r; j += 20)
            if (unions_avx2<5>(a, r, m, j)) return true;
        int rem = r - j;
        if (rem > 16) return unions_avx2<5>(a, r, m, j);
        if (rem > 12) return unions_avx2<4>(a, r, m, j);
        if (rem > 8)  return unions_avx2<3>(a, r, m, j);
        if (rem > 4)  return unions_avx2<2>(a, r, m, j);
        if (rem > 0)  return unions_avx2<1>(a, r, m, j);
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
