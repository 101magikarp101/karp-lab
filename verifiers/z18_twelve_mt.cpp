// Multi-threaded independent verifier for 17x12 weight-120 (all cols 10), q=1..9.
// Uses verifiers/z18_twelve.cpp's algorithm (4-set counting, first-8 overlap ordering,
// unmarked columns) + exact per-column availability + depth-4 thread split.
#include <algorithm>
#include <atomic>
#include <bit>
#include <bitset>
#include <iostream>
#include <thread>
#include <vector>
using namespace std;
using U = unsigned;
using Set = bitset<4096>;
Set group[9], orderMask[4096], avoid[4096], contain[12], omit[12], after[4096];
int degree[17];
vector<U> fours[4096];
constexpr int SPLIT_DEPTH = 4;

struct Task {
    U row[SPLIT_DEPTH];
    int hits[12];
    uint8_t used[4096];
    U ties;
    Set pool;
};

struct Worker {
    U row[17];
    int hits[12];
    uint8_t used[4096];
    long long visits[18]{};

    bool visit(int n, U ties, Set pool, atomic<bool>& stop) {
        if (stop.load(memory_order_relaxed)) return false;
        visits[n]++;
        if (n == 17) return true;
        int d = degree[n];
        int left = 17 - n;
        for (int j = 0; j < 12; j++) {
            if (hits[j] > 10 || hits[j] + left < 10) return false;
            if (hits[j] == 10) pool &= omit[j];
            if (hits[j] + left == 10) pool &= contain[j];
        }
        Set possible = pool & group[d];
        if (n >= 5) {
            int end = n;
            while (end < 17 && degree[end] == d) end++;
            if (int(possible.count()) < end - n) return false;
            if (end == 17) {
                for (int j = 0; j < 12; j++) {
                    if (int((possible & contain[j]).count()) < 10 - hits[j]) return false;
                    if (int((possible & omit[j]).count()) < left - (10 - hits[j])) return false;
                }
            }
        }
        possible &= orderMask[ties];
        for (U m = possible._Find_first(); m < 4096; m = possible._Find_next(m)) {
            row[n] = m;
            Set next = pool & after[m];
            for (U f : fours[m]) if (++used[f] == 2) next &= avoid[f];
            for (int j = 0; j < 12; j++) hits[j] += m >> j & 1;
            if (visit(n + 1, ties & ~(m ^ (m << 1)), next, stop)) return true;
            for (int j = 0; j < 12; j++) hits[j] -= m >> j & 1;
            for (U f : fours[m]) used[f]--;
        }
        return false;
    }
};

long long prefixVisits[18]{};
vector<Task> tasks;
U pRow[SPLIT_DEPTH];
int pHits[12]{};
uint8_t pUsed[4096]{};

void collect(int n, U ties, Set pool) {
    if (n == SPLIT_DEPTH) {
        Task t;
        copy(pRow, pRow + SPLIT_DEPTH, t.row);
        copy(pHits, pHits + 12, t.hits);
        copy(pUsed, pUsed + 4096, t.used);
        t.ties = ties; t.pool = pool;
        tasks.push_back(t);
        return;
    }
    prefixVisits[n]++;
    int d = degree[n];
    int left = 17 - n;
    for (int j = 0; j < 12; j++) {
        if (pHits[j] > 10 || pHits[j] + left < 10) return;
        if (pHits[j] == 10) pool &= omit[j];
        if (pHits[j] + left == 10) pool &= contain[j];
    }
    Set possible = pool & group[d] & orderMask[ties];
    for (U m = possible._Find_first(); m < 4096; m = possible._Find_next(m)) {
        pRow[n] = m;
        Set next = pool & after[m];
        for (U f : fours[m]) if (++pUsed[f] == 2) next &= avoid[f];
        for (int j = 0; j < 12; j++) pHits[j] += m >> j & 1;
        collect(n + 1, ties & ~(m ^ (m << 1)), next);
        for (int j = 0; j < 12; j++) pHits[j] -= m >> j & 1;
        for (U f : fours[m]) pUsed[f]--;
    }
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) return 2;
    int q = stoi(argv[1]);
    int nthreads = argc == 3 ? stoi(argv[2]) : int(thread::hardware_concurrency());
    if (q < 1 || q > 9) return 2;
    for (int i = 0; i < 17; i++) degree[i] = i < q ? 8 : i < 18 - q ? 7 : 6;
    for (U m = 0; m < 4096; m++) {
        int d = popcount(m);
        if (d < 6 || d > 8) continue;
        group[d].set(m);
        for (int j = 0; j < 12; j++) {
            if (m >> j & 1) contain[j].set(m);
            else omit[j].set(m);
        }
        for (U f = m; f; f = (f - 1) & m)
            if (popcount(f) == 4) fours[m].push_back(f);
        for (U x = 0; x < 4096; x++) {
            if (!(x & m & ~(m << 1))) orderMask[x].set(m);
            if ((m & x) != x) avoid[x].set(m);
            int diff = popcount(m & 255) - popcount(x & 255);
            if (popcount(m & x) <= 5 && (d < popcount(x) ||
                (d == popcount(x) && (diff < 0 || (!diff && m > x))))) after[x].set(m);
        }
    }
    collect(0, 4094, Set{}.set());
    atomic<size_t> nextTask{0};
    atomic<bool> found{false};
    vector<Worker> workers(nthreads);
    vector<thread> pool;
    U witness[17]{};
    for (int t = 0; t < nthreads; t++) {
        pool.emplace_back([&, t]() {
            auto& wk = workers[t];
            while (!found.load(memory_order_relaxed)) {
                size_t idx = nextTask.fetch_add(1, memory_order_relaxed);
                if (idx >= tasks.size()) break;
                const auto& tk = tasks[idx];
                copy(tk.row, tk.row + SPLIT_DEPTH, wk.row);
                copy(tk.hits, tk.hits + 12, wk.hits);
                copy(tk.used, tk.used + 4096, wk.used);
                if (wk.visit(SPLIT_DEPTH, tk.ties, tk.pool, found)) {
                    if (!found.exchange(true)) copy(wk.row, wk.row + 17, witness);
                    break;
                }
            }
        });
    }
    for (auto& th : pool) th.join();
    long long total[18]{};
    for (int i = 0; i < 18; i++) total[i] = prefixVisits[i];
    for (const auto& wk : workers)
        for (int i = 0; i < 18; i++) total[i] += wk.visits[i];
    if (found) for (auto x : witness) cout << x << " ";
    cout << "check12_mt q=" << q << " tasks=" << tasks.size()
         << (found ? " CORE_FOUND" : " NO_CORE") << " |";
    for (auto x : total) cout << " " << x;
    cout << endl;
}
