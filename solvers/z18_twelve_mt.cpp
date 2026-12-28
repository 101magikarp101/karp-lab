// Multi-threaded + column-availability-pruned 17x12 weight-120 (all cols 10) search.
// Checks whether any 17x12 K_{3,4}-free core exists with all 12 columns of size 10
// and q rows of size 8, 18-2q of size 7, q-1 of size 6.
#include <array>
#include <atomic>
#include <bit>
#include <bitset>
#include <iostream>
#include <thread>
#include <vector>
using namespace std;
using U = unsigned;
using Set = bitset<928>;
using Pool = array<Set, 3>;
Pool legal[4096], canonical[4096], take[12], omit[12];
vector<U> masks[3];
int degree[17], countLeft[18][3];
constexpr int SPLIT_DEPTH = 4;

struct Task {
    U row[SPLIT_DEPTH];
    int rem[12];
    U ties;
    Pool pool;
};

struct Worker {
    U row[17];
    int rem[12];
    long long nodes[18]{};

    bool visit(int n, U ties, Pool pool, atomic<bool>& stop) {
        if (stop.load(memory_order_relaxed)) return false;
        nodes[n]++;
        if (n == 17) return true; // report if ANY core exists!
        int d = degree[n];
        int left = 17 - n;
        for (int j = 0; j < 12; j++) {
            if (rem[j] < 0 || rem[j] > left) return false;
            if (rem[j] == left)
                for (int k = 0; k <= d; k++) pool[k] &= take[j][k];
            else if (rem[j] == 0)
                for (int k = 0; k <= d; k++) pool[k] &= omit[j][k];
        }
        if (n >= 5) {
            for (int k = 0; k <= d; k++)
                if (int(pool[k].count()) < countLeft[n][k]) return false;
            // Column availability across remaining sizes
            if (d == 1 && countLeft[n][0] == 0) {
                // Only size-7 rows remain (e.g. q=1 for n>=1): exact per-column availability!
                for (int j = 0; j < 12; j++) {
                    if (int((pool[1] & take[j][1]).count()) < rem[j]) return false;
                    if (int((pool[1] & omit[j][1]).count()) < left - rem[j]) return false;
                }
            }
        }
        Set choices = pool[d] & canonical[ties][d];
        for (int i = choices._Find_first(); i < 928; i = choices._Find_next(i)) {
            U x = masks[d][i];
            row[n] = x;
            Pool next;
            for (int k = 0; k <= d; k++) next[k] = pool[k] & legal[x][k];
            next[d] &= ~(Set{}.set() >> (927 - i));
            for (int j = 0; j < n; j++) {
                U common = x & row[j];
                if (popcount(common) >= 4)
                    for (int k = 0; k <= d; k++) next[k] &= legal[common][k];
            }
            for (int j = 0; j < 12; j++) rem[j] -= x >> j & 1;
            if (visit(n + 1, ties & ~(x ^ (x << 1)), next, stop)) return true;
            for (int j = 0; j < 12; j++) rem[j] += x >> j & 1;
        }
        return false;
    }
};

long long prefixNodes[18]{};
vector<Task> tasks;
U pRow[SPLIT_DEPTH];
int pRem[12];

void collect(int n, U ties, Pool pool) {
    if (n == SPLIT_DEPTH) {
        Task t;
        copy(pRow, pRow + SPLIT_DEPTH, t.row);
        copy(pRem, pRem + 12, t.rem);
        t.ties = ties; t.pool = pool;
        tasks.push_back(t);
        return;
    }
    prefixNodes[n]++;
    int d = degree[n];
    int left = 17 - n;
    for (int j = 0; j < 12; j++) {
        if (pRem[j] < 0 || pRem[j] > left) return;
        if (pRem[j] == left)
            for (int k = 0; k <= d; k++) pool[k] &= take[j][k];
        else if (pRem[j] == 0)
            for (int k = 0; k <= d; k++) pool[k] &= omit[j][k];
    }
    Set choices = pool[d] & canonical[ties][d];
    for (int i = choices._Find_first(); i < 928; i = choices._Find_next(i)) {
        U x = masks[d][i];
        pRow[n] = x;
        Pool next;
        for (int k = 0; k <= d; k++) next[k] = pool[k] & legal[x][k];
        next[d] &= ~(Set{}.set() >> (927 - i));
        for (int j = 0; j < n; j++) {
            U common = x & pRow[j];
            if (popcount(common) >= 4)
                for (int k = 0; k <= d; k++) next[k] &= legal[common][k];
        }
        for (int j = 0; j < 12; j++) pRem[j] -= x >> j & 1;
        collect(n + 1, ties & ~(x ^ (x << 1)), next);
        for (int j = 0; j < 12; j++) pRem[j] += x >> j & 1;
    }
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) return 2;
    int q = stoi(argv[1]);
    int nthreads = argc == 3 ? stoi(argv[2]) : int(thread::hardware_concurrency());
    if (q < 1 || q > 9) return 2;
    for (int i = 0; i < 17; i++) {
        degree[i] = i < q ? 2 : i < 18 - q ? 1 : 0;
        for (int j = 0; j <= i; j++) countLeft[j][degree[i]]++;
    }
    for (U m = 0; m < 4096; m++) {
        int d = popcount(m) - 6;
        if (d < 0 || d > 2) continue;
        int k = masks[d].size();
        masks[d].push_back(m);
        for (U x = 0; x < 4096; x++) {
            if (popcount(x & m) < (popcount(x) >= 6 ? 6 : 4)) legal[x][d].set(k);
            if (!(x & m & ~(m << 1))) canonical[x][d].set(k);
        }
        for (int j = 0; j < 12; j++) {
            if (m >> j & 1) take[j][d].set(k);
            else omit[j][d].set(k);
        }
    }
    fill(pRem, pRem + 12, 10);
    collect(0, 4094, legal[0]);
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
                copy(tk.rem, tk.rem + 12, wk.rem);
                if (wk.visit(SPLIT_DEPTH, tk.ties, tk.pool, found)) {
                    if (!found.exchange(true)) copy(wk.row, wk.row + 17, witness);
                    break;
                }
            }
        });
    }
    for (auto& th : pool) th.join();
    long long totalNodes[18]{};
    for (int i = 0; i < 18; i++) totalNodes[i] = prefixNodes[i];
    for (const auto& wk : workers)
        for (int i = 0; i < 18; i++) totalNodes[i] += wk.nodes[i];
    if (found) for (auto m : witness) cout << m << " ";
    cout << "q=" << q << " tasks=" << tasks.size() << (found ? " CORE_FOUND" : " NO_CORE") << " |";
    for (auto v : totalNodes) cout << " " << v;
    cout << endl;
}
