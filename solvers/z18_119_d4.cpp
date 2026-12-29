// Exact 10-thread solver for E=198 deg-12 load-119 cores (col sizes in {9,10,11}, c9-c11=1)
// with row sizes in [4, firstRow] (EXACT: deg>=10 with 6 outside cols => core row size >= 4!).
// Checks if any core packs <=6 outside cols of sizes in {11,12} with total excess >= 7.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <thread>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = unsigned;
#ifndef REQUIRED_EXCESS
#define REQUIRED_EXCESS 7
#endif
constexpr int requiredExcess = REQUIRED_EXCESS;
static_assert(requiredExcess == 6 || requiredExcess == 7);

constexpr int WIDTH = 12, LIMIT = 1 << WIDTH, W = 15, SPLIT_DEPTH = 4;
using Set = array<uint64_t, W>;
using Pool = array<Set, 13>;

vector<U> masks[13];
int wordsD[13];
Pool avoid4[LIMIT], canon[LIMIT], takeM[12], omitM[12];
Pool pairAtLeast[4], belowSix[LIMIT], belowFiveFromEight;
int firstRow, anchorA, anchorB, commonSize, minEleven;
bool smallPairs;
std::array<int,17> fixedSizes{};
constexpr int columnGroup = 11;

inline void setBit(Set& s, int k) { s[k >> 6] |= 1ULL << (k & 63); }
inline void andEq(Set& a, const Set& b, int nw) { for (int w = 0; w < nw; w++) a[w] &= b[w]; }

struct Task { U rows[SPLIT_DEPTH]; int weight, high, start; U ties; Pool pool; int colCnt[12]; };

// A globally least completion cannot have a smaller reordered
// prefix. Try every permutation of its equal-size prefix rows,
// ordering columns by their histories to give the least masks for
// that row order. The task indices themselves stay unchanged.
bool canonical(const U* rows) {
    array<int, SPLIT_DEPTH> order, sizes;
    for (int i = 0; i < SPLIT_DEPTH; ++i) {
        order[i] = i;
        sizes[i] = popcount(rows[i]);
    }
    while (next_permutation(order.begin(), order.end())) {
        bool sameSizes = true;
        for (int i = 0; i < SPLIT_DEPTH; ++i)
            sameSizes &= sizes[i] == sizes[order[i]];
        if (!sameSizes) continue;
        U columns[12]{};
        for (int i : order)
            for (int j = 0; j < 12; ++j)
                columns[j] = (columns[j] << 1) | ((rows[i] >> j) & 1);
        sort(columns, columns+12, greater<U>());
        U reordered[SPLIT_DEPTH]{};
        for (int i = 0; i < SPLIT_DEPTH; ++i)
            for (int j = 0; j < 12; ++j)
                reordered[i] |= ((columns[j] >> (SPLIT_DEPTH - 1 - i)) & 1) << j;
        if (lexicographical_compare(reordered, reordered + SPLIT_DEPTH, rows, rows + SPLIT_DEPTH))
            return false;
    }
    return true;
}

struct Worker {
    U rows[17], cols[12], blocked[17][17][17];
    int colCnt[12];
    vector<U> options;
    long long nodes[18]{}, colOk = 0, hasSup = 0, has12 = 0;

    bool pack(int n, int left, int slots) {
        if (left <= 0) return true;
        if (!slots) return false;
        for (int i = n - 1; i >= 0; i--) {
            int gain = popcount(options[i]) - 10;
            if (gain * slots < left) break;
            if (gain >= left) return true;
            vector<U> save;
            for (int j = 0; j <= i; j++) {
                U common = options[i] & options[j];
                bool ok = true;
                for (int a = 1; a < 12 && ok; a++)
                    for (int b = 0; b < a; b++)
                        if (popcount(common & cols[a] & cols[b]) >= 4) { ok = false; break; }
                if (ok) save.push_back(options[j]);
            }
            int end = save.size();
            options.swap(save);
            bool found = pack(end, left - gain, slots - 1);
            options.swap(save);
            if (found) return true;
        }
        return false;
    }

    void supports(U selected, U pool, int size) {
        if (size >= 11 && size <= 12) options.push_back(selected);
        if (size == 12) return;
        while (pool && size + popcount(pool) >= 11) {
            int i = countr_zero(pool);
            pool &= pool - 1;
            U next = pool;
            for (U a = selected; a; a &= a - 1)
                for (U b = a & (a - 1); b; b &= b - 1)
                    next &= ~blocked[countr_zero(a)][countr_zero(b)][i];
            if (size + 1 + popcount(next) >= 11) supports(selected | (1u << i), next, size + 1);
        }
    }

    bool complete() {
        int c9 = 0, c11 = 0;
        for (int j = 0; j < 12; j++) {
            if (colCnt[j] < 9 || colCnt[j] > 11) return false;
            if (colCnt[j] == 9) c9++;
            if (colCnt[j] == 11) c11++;
        }
        if (c9 - c11 != 1 || c11 < minEleven) return false;
        colOk++;
        fill(cols, cols + 12, 0);
        for (int i = 0; i < 17; i++)
            for (int j = 0; j < 12; j++) cols[j] |= (rows[i] >> j & 1) << i;
        for (int i = 0; i < 17; i++)
            for (int j = i + 1; j < 17; j++) {
                U ij = rows[i] & rows[j];
                if (popcount(ij) < 3) {
                    for (int k = j + 1; k < 17; k++) blocked[i][j][k] = 0;
                    continue;
                }
                for (int k = j + 1; k < 17; k++) {
                    U m = ij & rows[k];
                    blocked[i][j][k] = 0;
                    if (popcount(m) == 3) {
                        U common = 131071;
                        for (U x = m; x; x &= x - 1) common &= cols[countr_zero(x)];
                        blocked[i][j][k] = common;
                    }
                }
            }
        options.clear();
        supports(0, 131071, 0);
        if (options.empty()) return false;
        hasSup++;
        sort(options.begin(), options.end(), [](U a, U b) { return popcount(a) < popcount(b); });
        if (popcount(options.back()) == 12) ++has12;
        else if (requiredExcess == 7) return false;
        return pack(options.size(), requiredExcess, 6);
    }

    bool visit(int n, int weight, int high, int start, U ties, Pool pool, atomic<bool>& stop) {
        if (stop.load(memory_order_relaxed)) return false;
        ++nodes[n];
        if (n == 17) return complete();
        int left = 17 - n, deficit = 0, canReachEleven = 0, canFinishNine = 0;
        int low = (weight + left - 1) / left;
        high = min(high, weight - 4 * (left - 1));
        if (fixedSizes[0]) low = high = fixedSizes[n];
        if (!n && firstRow && !fixedSizes[0]) high = min(high, firstRow), low = max(low, firstRow);
        if (low > high || high < 4) return false;
        for (int j = 0; j < 12; j++) {
            if (colCnt[j] > 11 || colCnt[j] + left < 9) return false;
            if (colCnt[j] < 9) deficit += 9 - colCnt[j];
            canReachEleven += colCnt[j] + left >= 11;
            canFinishNine += colCnt[j] <= 9;
            if (colCnt[j] == 11) {
                for (int v = 4; v <= high; v++) andEq(pool[v], omitM[j][v], wordsD[v]);
            } else if (colCnt[j] + left == 9) {
                for (int v = 4; v <= high; v++) andEq(pool[v], takeM[j][v], wordsD[v]);
            }
        }
        if (deficit > weight || canReachEleven < minEleven || canFinishNine < minEleven + 1)
            return false;
        if (anchorA) {
            int shared = 0;
            for (int j = 0; j < commonSize; ++j) shared += colCnt[j];
            int need = 9 * commonSize - shared - 3 * (left - 1);
            if (need > 3) return false;
            if (need > 0)
                for (int v = 4; v <= high; ++v)
                    andEq(pool[v], pairAtLeast[need][v], wordsD[v]);
        }
        for (int d = high; d >= low; d--) {
            int begin = (n && (!fixedSizes[0] || n != columnGroup) && d == popcount(rows[n - 1])) ? start : 0;
            int nw = wordsD[d];
            int sw = begin >> 6;
            for (int w = sw; w < nw; w++) {
                uint64_t b = pool[d][w] & canon[ties][d][w];
                if (fixedSizes[0]) b &= (n < columnGroup ? takeM[11] : omitM[11])[d][w];
                if (w == sw && (begin & 63)) b &= ~((1ULL << (begin & 63)) - 1);
                for (; b; b &= b - 1) {
                    int k = (w << 6) + countr_zero(b);
                    U m = masks[d][k];
                    rows[n] = m;
                    for (int j = 0; j < 12; j++) colCnt[j] += (m >> j & 1);
                    Pool next;
                    int upper = fixedSizes[0] ? firstRow : min(d, weight - d - 4 * (left - 2));
                    for (int v = 4; v <= upper; v++) next[v] = pool[v];
                    if (smallPairs)
                        for (int v = 4; v <= upper; ++v)
                            andEq(next[v], belowSix[m][v], wordsD[v]);
                    for (int i = 0; i < n; i++) {
                        U common = m & rows[i];
                        if (popcount(common) < 4) continue;
                        for (int v = 4; v <= upper; v++) andEq(next[v], avoid4[common][v], wordsD[v]);
                    }
                    if (visit(n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), next, stop)) return true;
                    for (int j = 0; j < 12; j++) colCnt[j] -= (m >> j & 1);
                }
            }
        }
        return false;
    }
};

vector<Task> tasks;
U pRows[SPLIT_DEPTH];
int pCol[12]{};

void collect(int n, int weight, int high, int start, U ties, Pool pool) {
    if (n == SPLIT_DEPTH) {
        Task t;
        copy(pRows, pRows + SPLIT_DEPTH, t.rows);
        copy(pCol, pCol + 12, t.colCnt);
        t.weight = weight; t.high = high; t.start = start; t.ties = ties; t.pool = pool;
        tasks.push_back(t);
        return;
    }
    int left = 17 - n, low = (weight + left - 1) / left;
    high = min(high, weight - 4 * (left - 1));
    if (fixedSizes[0]) low = high = fixedSizes[n];
    if ((!n && firstRow && !fixedSizes[0]) || (n == 2 && anchorA && anchorA < firstRow))
        high = min(high, firstRow), low = max(low, firstRow);
    if (low > high || high < 4) return;
    for (int d = high; d >= low; d--) {
        int begin = (n && d == popcount(pRows[n - 1])) ? start : 0;
        int nw = wordsD[d];
        int sw = begin >> 6;
        for (int w = sw; w < nw; w++) {
            uint64_t b = pool[d][w] & canon[ties][d][w];
            if (fixedSizes[0]) b &= takeM[11][d][w];
            if (w == sw && (begin & 63)) b &= ~((1ULL << (begin & 63)) - 1);
            for (; b; b &= b - 1) {
                int k = (w << 6) + countr_zero(b);
                U m = masks[d][k];
                pRows[n] = m;
                for (int j = 0; j < 12; j++) pCol[j] += (m >> j & 1);
                Pool next;
                int upper = fixedSizes[0] ? firstRow : min(d, weight - d - 4 * (left - 2));
                for (int v = 4; v <= upper; v++) next[v] = pool[v];
                if (smallPairs)
                    for (int v = 4; v <= upper; ++v)
                        andEq(next[v], belowSix[m][v], wordsD[v]);
                for (int i = 0; i < n; i++) {
                    U common = m & pRows[i];
                    if (popcount(common) < 4) continue;
                    for (int v = 4; v <= upper; v++) andEq(next[v], avoid4[common][v], wordsD[v]);
                }
                collect(n + 1, weight - d, d, k, ties & ~(m ^ (m << 1)), next);
                for (int j = 0; j < 12; j++) pCol[j] -= (m >> j & 1);
            }
        }
    }
}

int main(int argc, char** argv) {
    bool mapTasks = argc > 1 && string(argv[argc - 1]) == "--task-map";
    if (mapTasks) --argc;
    if (argc >= 3 && string(argv[argc - 2]) == "--min-eleven") {
        minEleven = stoi(argv[argc - 1]);
        if (minEleven < 0 || minEleven > 5) throw invalid_argument("invalid minimum eleven count");
        argc -= 2;
    }
    firstRow = argc > 1 ? stoi(argv[1]) : 9;
    int nthreads = argc > 2 ? stoi(argv[2]) : 10;
    string mode = argc > 5 ? argv[5] : "";
    smallPairs = mode == "--pair-at-most-five" || mode == "--pair-five";
    bool reduce = mode == "--canonical" || mode == "--pair-at-most-five";
    bool fixedCorner = mode == "--corner" && argc == 7;
    bool fixedProfile = (mode == "--eleven-column" || mode == "--eleven-column-small-pairs") && argc == 8;
    if (fixedProfile) {
        string inside = argv[6], outside = argv[7];
        auto nonincreasing = [](const string& degrees) {
            return is_sorted(degrees.rbegin(), degrees.rend());
        };
        if (inside.size() != columnGroup || outside.size() != 17 - columnGroup
            || !nonincreasing(inside) || !nonincreasing(outside))
            throw invalid_argument("invalid eleven-column row profile");
        int total = 0, maximum = 0, i = 0;
        for (char d : inside + outside) {
            int size = d - '0';
            if (size < 4 || size > 8) throw invalid_argument("invalid row size");
            fixedSizes[i++] = size;
            total += size;
            maximum = max(maximum, size);
        }
        if (total != 119 || firstRow != maximum) throw invalid_argument("incorrect row totals");
        reduce = false;
        smallPairs = mode == "--eleven-column-small-pairs";
    }
    if (mode == "--pair-six" && argc == 8) {
        commonSize = 6;
        anchorA = stoi(argv[6]);
        anchorB = stoi(argv[7]);
        if (firstRow < 7 || firstRow > 8 || anchorB < 6 || anchorB > anchorA || anchorA > firstRow)
            throw invalid_argument("invalid anchor sizes");
    }
    if (mode == "--pair-five" && argc == 7) {
        commonSize = 5;
        anchorA = 8;
        anchorB = stoi(argv[6]);
        if (firstRow != 8 || anchorB < 5 || anchorB > 8)
            throw invalid_argument("invalid size-five-intersection anchor");
    }
    if ((argc > 5 && !reduce && !anchorA && !fixedCorner && !fixedProfile) || firstRow < 0 || firstRow > 12 || nthreads < 1)
        throw invalid_argument("usage: z18_119_d4 first threads [begin [end [--canonical|--pair-at-most-five|--pair-six a b|--pair-five b|--corner height|--eleven-column inside outside]]] [--min-eleven c]");
    for (U m = 0; m < LIMIT; m++) {
        int d = popcount(m);
        if (d < 4) continue;
        int k = masks[d].size();
        masks[d].push_back(m);
        for (U t = 0; t < LIMIT; t++) {
            if (popcount(t & m) < 4) setBit(avoid4[t][d], k);
            if (smallPairs && popcount(t & m) < 6) setBit(belowSix[t][d], k);
            if (!(t & m & ~(m << 1))) setBit(canon[t][d], k);
        }
        for (int t = 1; anchorA && t <= 3; ++t)
            if (popcount(m & ((1u << commonSize) - 1)) >= t) setBit(pairAtLeast[t][d], k);
        if (commonSize == 5 && popcount(m & 255u) < 5)
            setBit(belowFiveFromEight[d], k);
        for (int j = 0; j < 12; j++) {
            if (m >> j & 1) setBit(takeM[j][d], k);
            else setBit(omitM[j][d], k);
        }
    }
    for (int d = 4; d <= 12; d++) wordsD[d] = (masks[d].size() + 63) >> 6;
    if (fixedCorner) {
        int height = stoi(argv[6]);
        if (height < 9 || height > 11 || firstRow != 8 || nthreads != 1)
            throw invalid_argument("corner mode needs maximum eight, one worker, and height 9 to 11");
        int id = 0;
        U mask;
        while (cin >> mask) {
            Worker worker{};
            Pool pool = avoid4[0];
            int weight = 119;
            U ties = LIMIT - 2;
            for (int i = 0; i < height; ++i) {
                if (i && !(cin >> mask)) throw invalid_argument("incomplete corner");
                if (mask >= 2048 || popcount(mask) < 3 || popcount(mask) > 7)
                    throw invalid_argument("invalid corner row");
                U row = mask | 2048u;
                worker.rows[i] = row;
                ties &= ~(row ^ (row << 1));
                weight -= popcount(row);
                for (U bits = row; bits; bits &= bits - 1)
                    ++worker.colCnt[countr_zero(bits)];
                for (int j = 0; j < i; ++j) {
                    U common = row & worker.rows[j];
                    if (popcount(common) < 4) continue;
                    for (int d = 4; d <= firstRow; ++d)
                        andEq(pool[d], avoid4[common][d], wordsD[d]);
                }
                for (int j = 0; j < i; ++j)
                    for (int k = 0; k < j; ++k)
                        if (popcount(row & worker.rows[j] & worker.rows[k]) >= 4)
                            throw invalid_argument("corner contains a 3 by 3");
            }
            for (int d = 4; d <= firstRow; ++d)
                andEq(pool[d], omitM[11][d], wordsD[d]);
            atomic<bool> stop{false};
            bool possible = worker.visit(height, weight, firstRow, 0, ties, pool, stop);
            cout << id++ << '\t' << worker.colOk << '\t' << worker.has12
                 << '\t' << possible << endl;
            if (possible) {
                cout << "possible-core";
                for (U row : worker.rows) cout << '\t' << row;
                cout << endl;
                return 1;
            }
        }
        return 0;
    }
    if (anchorA) {
        pRows[0] = (1u << anchorA) - 1;
        U common = (1u << commonSize) - 1;
        pRows[1] = common | (((1u << (anchorB - commonSize)) - 1) << anchorA);
        for (int j = 0; j < 12; ++j)
            pCol[j] = ((pRows[0] >> j) & 1) + ((pRows[1] >> j) & 1);
        U changed = (pRows[0] ^ (pRows[0] << 1)) | (pRows[1] ^ (pRows[1] << 1));
        Pool initial = avoid4[common];
        if (smallPairs) {
            for (int d = 4; d <= firstRow; ++d) {
                andEq(initial[d], belowSix[pRows[0]][d], wordsD[d]);
                andEq(initial[d], belowSix[pRows[1]][d], wordsD[d]);
                if (d > anchorB) andEq(initial[d], belowFiveFromEight[d], wordsD[d]);
            }
        }
        collect(2, 119 - anchorA - anchorB, firstRow, 0, (LIMIT - 2) & ~changed, initial);
    } else {
        U ties = fixedProfile ? 2046 : LIMIT - 2;
        collect(0, 119, 12, 0, ties, avoid4[0]);
    }
    cerr << "first=" << firstRow << " tasks=" << tasks.size() << endl;
    size_t begin = argc > 3 ? stoull(argv[3]) : 0;
    size_t end = argc > 4 ? stoull(argv[4]) : tasks.size();
    if (begin >= end || end > tasks.size()) throw invalid_argument("invalid task range");
    vector<size_t> selected;
    for (size_t i = begin; i < end; ++i)
        if (!reduce || canonical(tasks[i].rows)) selected.push_back(i);
    if (mapTasks) {
        for (size_t i : selected) {
            cout << i;
            for (U row : tasks[i].rows) cout << '\t' << row;
            cout << '\n';
        }
        return 0;
    }
    atomic<size_t> nextTask{0}, doneTask{0};
    cerr << selected.size() << " selected out of " << end - begin << " tasks" << endl;
    cerr << "task range [" << begin << ',' << end << ")" << endl;
    atomic<bool> found{false};
    vector<Worker> workers(nthreads);
    vector<thread> pool;
    mutex receiptLock;
    for (int t = 0; t < nthreads; t++) {
        pool.emplace_back([&, t]() {
            auto& wk = workers[t];
            while (!found.load(memory_order_relaxed)) {
                size_t idx = nextTask.fetch_add(1, memory_order_relaxed);
                if (idx >= selected.size()) break;
                const auto& tk = tasks[selected[idx]];
                copy(tk.rows, tk.rows + SPLIT_DEPTH, wk.rows);
                copy(tk.colCnt, tk.colCnt + 12, wk.colCnt);
                long long leafBefore = wk.nodes[17];
                long long colBefore = wk.colOk;
                long long supportBefore = wk.hasSup;
                long long twelveBefore = wk.has12;
                if (wk.visit(SPLIT_DEPTH, tk.weight, tk.high, tk.start, tk.ties, tk.pool, found)) {
                    if (!found.exchange(true)) {
                        lock_guard lock(receiptLock);
                        cout << "possible-core";
                        for (U r : wk.rows) cout << '\t' << r;
                        cout << endl;
                    }
                    break;
                }
                if ((reduce || anchorA || fixedProfile) && !found.load(memory_order_relaxed)) {
                    lock_guard lock(receiptLock);
                    cout << "done-task\t" << selected[idx] << '\t' << wk.nodes[17] - leafBefore
                         << '\t' << wk.colOk - colBefore << '\t' << wk.hasSup - supportBefore
                         << '\t' << wk.has12 - twelveBefore << endl;
                }
                size_t d = doneTask.fetch_add(1, memory_order_relaxed) + 1;
                if (d % 10 == 0) cerr << "done " << d << "/" << selected.size() << endl;
            }
        });
    }
    for (auto& th : pool) th.join();
    long long totCol = 0, totSup = 0, totLeaf = 0, tot12 = 0;
    for (auto& wk : workers) {
        totCol += wk.colOk; totSup += wk.hasSup; totLeaf += wk.nodes[17]; tot12 += wk.has12;
    }
    cout << "119-d4 first=" << firstRow << (found ? " POSSIBLE" : " EXCLUDED")
         << " begin=" << begin << " end=" << end
         << " selected=" << selected.size() << " done=" << doneTask.load() << " tasks=" << tasks.size() << " leaves=" << totLeaf
         << " colOk=" << totCol << " hasSup=" << totSup << " has12=" << tot12 << endl;
    return found ? 1 : 0;
}
