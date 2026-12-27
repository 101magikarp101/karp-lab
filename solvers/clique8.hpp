// Maximum size, capped at eight, of a disjoint subfamily of up to
// 8192 rows. Edges point to higher indices. Restrict to the later
// neighbors of each first vertex and renumber them densely.
#pragma once
#include <algorithm>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <vector>
#if defined(__BMI2__) && !defined(CLIQUE_SCALAR)
#include <immintrin.h>
#endif

class Clique8 {
    using U = std::uint64_t;
    using Graph = std::vector<std::vector<U>>;
    int best = 0;

    static U extract(U row, U mask) {
#if defined(__BMI2__) && !defined(CLIQUE_SCALAR)
        return _pext_u64(row,mask);
#else
        U result = 0, bit = 1;
        for (; mask; mask &= mask-1, bit <<= 1)
            if (row & (mask & -mask)) result |= bit;
        return result;
#endif
    }

    template<int W> struct alignas(64) Bits { U words[W]; };

    // At depth D, all set bits refer to later vertices adjacent to
    // every chosen vertex. Prune by the remaining cardinality.
    template<int W, int D>
    void expand(const Bits<W>* graph, const Bits<W>& a) {
        int n = 0;
        for (int i = 0; i < W; ++i) n += std::popcount(a.words[i]);
        if (n+D <= best || !n) return;
        best = std::max(best,D+1);
        if constexpr (D < 7) {
            for (int i = 0; i < W; ++i) {
                U v = a.words[i];
                while (v && n+D > best) {
                    auto& b = graph[i*64+std::countr_zero(v)];
                    v &= v-1;
                    --n;
                    Bits<W> t;
                    for (int j = 0; j < W; ++j)
                        t.words[j] = a.words[j] & b.words[j];
                    expand<W,D+1>(graph,t);
                    if (best == 8) return;
                }
            }
        }
    }

    template<int W>
    void subgraph(const Graph& adj, int size, const int* indices) {
        std::vector<Bits<W>> graph(size);
        int chunks[128], k = 0;
        U mask[128]{};
        for (int i = 0; i < size; ++i) {
            int w = indices[i]/64;
            if (!mask[w]) chunks[k++] = w;
            mask[w] |= U(1) << (indices[i]%64);
        }
        for (int j = 0; j < size; ++j) {
            const auto& row = adj[indices[j]];
            int offset = 0;
            U buf[W+1]{};
            // Concatenate the extracted bits from each nonempty word.
            for (int z = 0; z < k; ++z) {
                int i = chunks[z], f = offset%64;
                U t = extract(row[i],mask[i]);
                buf[offset/64] |= t << f;
                if (f) buf[offset/64+1] |= t >> (64-f);
                offset += std::popcount(mask[i]);
            }
            std::copy_n(buf,W,graph[j].words);
        }
        best = std::max(best,2);
        for (const auto& r : graph) {
            expand<W,2>(graph.data(),r);
            if (best == 8) return;
        }
    }

public:
    template<class List>
    int solve(const List& rows) {
        if (rows.size()>8192) throw std::runtime_error("large list");
        int n = int(rows.size());
        best = n ? 1 : 0;
        Graph adj(n,std::vector<U>((n+63)/64));
        for (int i = 0; i < n; ++i)
            for (int j = i+1; j < n; ++j)
                if ((rows[i]&rows[j]).none()) adj[i][j/64] |= U(1) << (j%64);
        int idx[8192];
        for (int i = 0; i < n && best < 8; ++i) {
            int k = 0;
            for (int j = 0; j < int(adj[i].size()); ++j)
                for (U w = adj[i][j]; w; w &= w-1)
                    idx[k++] = 64*j + std::countr_zero(w);
            if (k+1 <= best) continue;
            if (k<=512) subgraph<8>(adj,k,idx);
            else if (k<=1024) subgraph<16>(adj,k,idx);
            else if (k<=1536) subgraph<24>(adj,k,idx);
            else subgraph<128>(adj,k,idx);
        }
        return best;
    }
};
