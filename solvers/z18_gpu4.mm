#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#define main pair_main
#include "z18_pair_A.cpp"
#undef main
unsigned ctz(unsigned x) { return countr_zero(x); }
#include "z18_gpu4.metal"
static_assert(sizeof(Chain) == 58 * 4);

Grid grid(const uint* p) {
    Grid a;
    copy(p, p + 18, a.begin());
    return a;
}
void check(const Chain& s, int maxGap) {
    Grid a = grid(s.a), b = grid(s.best);
    int w = 0, t = 0;
    for (int i = 0; i < 18; i++) { w += popcount(a[i]); t += popcount(b[i]); }
    if (w != 197 - s.gap || s.gap < 0 || s.gap > maxGap || t != 197 ||
        transpose(a) != grid(s.a + 18) || count44(a) != s.energy || count44(b) != s.low)
        abort();
}
void cpu(Chain& s, uint id, const int* noise, uint step, uint period, int baseSpread, int mode, bool test) {
    uint base = s.key + step * 129u;
    uint r = mix32(base) % 36u;
    int temp, penalty, spread, maxGap;
    schedule(id, step, period, baseSpread, mode, temp, penalty, spread, maxGap);

    Work w{};
    uint line = s.a[r];
    const uint* col = s.a + (r < 18 ? 18 : 0);
    uint selfBit = ~(1u << (r % 18));
    for (uint bit = 0; bit < 18; bit++) {
        if ((line >> bit) & 1u) {
            w.ones[w.d] = bit;
            w.other[w.d] = col[bit] & selfBit;
            w.d++;
        } else {
            w.zeros[w.z] = bit;
            w.zcol[w.z] = col[bit];
            w.z++;
        }
    }
    int d = w.d, z = w.z;
    for (int ii = 0; ii < d; ii++)
    for (int jj = ii + 1; jj < d; jj++) {
        uint pij = w.other[ii] & w.other[jj];
        if (popcount(pij) < 3) continue;
        for (int k = jj + 1; k < d; k++) {
            uint pijk = pij & w.other[k];
            if (popcount(pijk) < 3) continue;
            for (int e = k + 1; e < d; e++) {
                uint c = popcount(pijk & w.other[e]);
                if (c >= 3) {
                    uint v = triples(c);
                    w.loss[ii] += v; w.loss[jj] += v; w.loss[k] += v; w.loss[e] += v;
                }
            }
            for (int m = 0; m < z; m++) {
                uint c = popcount(pijk & w.zcol[m]);
                if (c >= 3) {
                    uint v = triples(c);
                    w.gain_all[m] += v;
                    w.gain_sub[ii * z + m] += v;
                    w.gain_sub[jj * z + m] += v;
                    w.gain_sub[k * z + m] += v;
                }
            }
        }
    }
    int nmoves = 1 + d + z + d * z;
    Move best = {0, 0, 0, 2147483647};
    for (int mv = 0; mv < nmoves; mv++) {
        Move cur = evalMove(s, w, noise, base + 1, r, mv, temp, penalty, spread, maxGap);
        if (cur.score < best.score) best = cur;
        if (test && cur.score != 2147483647) {
            Grid a = grid(s.a + (r < 18 ? 0 : 18));
            a[r % 18] ^= cur.mask;
            if (count44(a) != s.energy + cur.delta) abort();
        }
    }
    applyMove(s, r, best);
}
double elapsed(Clock::time_point start) {
    return chrono::duration<double>(Clock::now() - start).count();
}
Grid loadGrid(const char* path) {
    ifstream in(path);
    Grid a{};
    string line;
    int r = 0;
    while (r < 18 && getline(in, line)) {
        if (line.size() < 18) continue;
        uint mask = 0;
        for (int c = 0; c < 18; c++) if (line[c] == '1') mask |= 1u << (17 - c);
        a[r++] = mask;
    }
    if (r != 18) abort();
    return a;
}
int main(int argc, char** argv) {
    if (argc < 6 || argc > 9) return 2;
    uint seed = stoul(argv[1]), n = stoul(argv[2]), steps = stoul(argv[3]), period = stoul(argv[4]);
    uint spread = argc >= 7 ? stoul(argv[6]) : 0;
    uint mode = argc >= 8 ? stoul(argv[7]) : 0;
    const char* initFile = argc >= 9 ? argv[8] : nullptr;
    if (!n || n > 65536 || steps > 100000000 || period < 64 || period > 1000000 || spread > 2048 || mode > 1)
        return 2;
    int maxGap = mode ? 6 : 4;
    bool test = !steps;
    if (test) steps = 128;
    @autoreleasepool {
        auto device = MTLCreateSystemDefaultDevice();
        if (!device) { cerr << "Metal unavailable\n"; return 3; }
        NSError* err = nil;
        NSString* source = [NSString stringWithContentsOfFile:@"solvers/z18_gpu4.metal"
                                                     encoding:NSUTF8StringEncoding error:&err];
        if (!source) { NSLog(@"%@", err); return 3; }
        auto lib = [device newLibraryWithSource:source options:nil error:&err];
        if (!lib) { NSLog(@"%@", err); return 3; }
        auto p = [device newComputePipelineStateWithFunction:[lib newFunctionWithName:@"walk"] error:&err];
        if (!p || p.threadExecutionWidth != 32) { NSLog(@"%@", err); return 3; }
        auto queue = [device newCommandQueue];
        auto states = [device newBufferWithLength:n * sizeof(Chain) options:MTLResourceStorageModeShared];
        auto table = [device newBufferWithLength:4096 * sizeof(int) options:MTLResourceStorageModeShared];
        auto noise = (int*)table.contents;
        for (int i = 0; i < 4096; i++) noise[i] = lround(-256 * log(-log((i + .5) / 4096.)));
        auto tbuf = [device newBufferWithLength:816 * 4 options:MTLResourceStorageModeShared];
        auto tptr = (uint8_t*)tbuf.contents;
        int tidx = 0;
        for (int k = 2; k < 18; k++)
            for (int j = 1; j < k; j++)
                for (int i = 0; i < j; i++) {
                    tptr[4 * tidx + 0] = i;
                    tptr[4 * tidx + 1] = j;
                    tptr[4 * tidx + 2] = k;
                    tptr[4 * tidx + 3] = 0;
                    tidx++;
                }
        auto data = (Chain*)states.contents;
        Search rng;
        rng.rng.seed(seed);
        Grid baseGrid{};
        if (initFile) baseGrid = loadGrid(initFile);
        for (uint i = 0; i < n; i++) {
            if (initFile) {
                rng.a = baseGrid;
                // Add ones until weight == 197
                int w = 0;
                for (auto x : rng.a) w += popcount(x);
                while (w < 197) {
                    int r = rng.rng() % 18, c = rng.rng() % 18;
                    if (!((rng.a[r] >> c) & 1u)) { rng.a[r] |= 1u << c; w++; }
                }
                while (w > 197) {
                    int r = rng.rng() % 18, c = rng.rng() % 18;
                    if ((rng.a[r] >> c) & 1u) { rng.a[r] &= ~(1u << c); w--; }
                }
                // Perturb by 8..47 random swaps depending on chain id
                int swaps = 8 + int(i % 40);
                for (int s = 0; s < swaps; s++) {
                    int r1 = rng.rng() % 18, c1 = rng.rng() % 18;
                    int r2 = rng.rng() % 18, c2 = rng.rng() % 18;
                    if (((rng.a[r1] >> c1) & 1u) && !((rng.a[r2] >> c2) & 1u)) {
                        rng.a[r1] &= ~(1u << c1);
                        rng.a[r2] |= 1u << c2;
                    }
                }
            } else {
                rng.start();
            }
            auto b = transpose(rng.a);
            copy(b.begin(), b.end(), data[i].a + 18);
            copy(rng.a.begin(), rng.a.end(), data[i].a);
            copy(rng.a.begin(), rng.a.end(), data[i].best);
            data[i].low = data[i].energy = count44(rng.a);
            data[i].gap = 0;
            data[i].key = rng.rng();
        }
        vector<Chain> ref(data, data + n);
        cout << device.name.UTF8String << " v4 seed " << seed << " n " << n << " steps " << steps
             << " period " << period << " spread " << spread << " mode " << mode
             << (initFile ? string(" init ") + initFile : "") << endl;
        uint batch = test ? 1 : clamp(4194304u / n, 64u, 1024u);
        uint packed = (mode << 16) | spread;
        int best = 10000000;
        double gpu = 0;
        auto start = Clock::now();
        for (uint step = 0; step < steps && best; step += batch) @autoreleasepool {
            uint len = min(steps - step, batch), args[4] = {step, len, period, packed};
            auto cmd = [queue commandBuffer];
            auto enc = [cmd computeCommandEncoder];
            [enc setComputePipelineState:p];
            [enc setBuffer:states offset:0 atIndex:0];
            [enc setBuffer:table offset:0 atIndex:1];
            [enc setBytes:args length:sizeof(args) atIndex:2];
            [enc setBuffer:tbuf offset:0 atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(n, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
            [enc endEncoding];
            [cmd commit];
            [cmd waitUntilCompleted];
            if (cmd.status != MTLCommandBufferStatusCompleted) { NSLog(@"%@", cmd.error); return 4; }
            gpu += cmd.GPUEndTime - cmd.GPUStartTime;
            for (uint i = 0; i < n; i++) {
                if (test) {
                    cpu(ref[i], i, noise, step, period, spread, mode, true);
                    if (memcmp(&ref[i], data + i, sizeof(Chain))) {
                        cerr << "mismatch " << i << " step " << step << endl;
                        return 5;
                    }
                }
                if (data[i].low < best) {
                    check(data[i], maxGap);
                    best = data[i].low;
                    save(grid(data[i].best), argv[5], best);
                }
            }
            if ((step / batch) % 8 == 7 || step + len == steps || !best)
                cout << step + len << "/" << steps << " best " << best << " GPU s " << gpu
                     << " wall s " << elapsed(start) << endl;
        }
        for (uint i = 0; i < n; i++) check(data[i], maxGap);
        if (!test && n <= 2048 && steps <= 2048) {
            auto t = Clock::now();
            for (uint i = 0; i < n; i++) {
                for (uint k = 0; k < steps; k++) cpu(ref[i], i, noise, k, period, spread, mode, false);
                if (memcmp(&ref[i], data + i, sizeof(Chain))) return 6;
            }
            cout << "CPU s " << elapsed(t) << endl;
        }
        cout << "PASS final recount" << endl;
    }
}
