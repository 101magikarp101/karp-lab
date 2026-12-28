#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#define main pair_main
#include "z18_pair_A.cpp"
#undef main
unsigned ctz(unsigned x) { return countr_zero(x); }
#include "z18_gpu_pt.metal"

Grid grid(const uint* p) {
    Grid a;
    copy(p, p + 18, a.begin());
    return a;
}
void writeGrid(const Grid& a, const char* path) {
    ofstream out(path);
    for (auto x : a) {
        for (int b = 17; b >= 0; b--) out << ((x >> b) & 1);
        out << "\n";
    }
}
void check(const Chain& s, int targetW) {
    Grid a = grid(s.a), b = grid(s.best);
    int w = 0, t = 0;
    for (int i = 0; i < 18; i++) { w += popcount(a[i]); t += popcount(b[i]); }
    if (w != targetW - s.gap || s.gap < 0 || s.gap > s.maxGap || t != targetW ||
        transpose(a) != grid(s.a + 18) || count44(a) != s.energy || count44(b) != s.low)
        abort();
}
double elapsed(Clock::time_point start) {
    return chrono::duration<double>(Clock::now() - start).count();
}
int main(int argc, char** argv) {
    if (argc < 7 || argc > 9) {
        cerr << "usage: gpu_pt seed ladders steps batch out targetW [spread] [maxGap]\n";
        return 2;
    }
    constexpr uint R = 32; // replicas per parallel-tempering ladder
    uint seed = stoul(argv[1]), ladders = stoul(argv[2]), steps = stoul(argv[3]), batch = stoul(argv[4]);
    int targetW = stoi(argv[6]);
    int baseSpread = argc >= 8 ? stoi(argv[7]) : 0;
    int maxGap = argc >= 9 ? stoi(argv[8]) : 6;
    uint n = ladders * R;
    if (!ladders || n > 65536 || steps > 100000000 || batch < 8 || batch > 1024 || targetW < 190 || targetW > 200)
        return 2;

    // Geometric temperature ladder from T_min = 0.04 (temp=10) to T_max = 1.40 (temp=358)
    // Replica 0 is pure greedy (temp=0) or ultra-cold (temp=8), replicas 1..31 geometric.
    int temps[R], pens[R];
    double betas[R];
    for (uint r = 0; r < R; r++) {
        double T = 0.05 * pow(2.60 / 0.05, double(r) / (R - 1));
        temps[r] = (r == 0) ? 8 : int(lround(256.0 * T));
        betas[r] = 256.0 / double(temps[r]);
        pens[r] = int(lround(3584.0 - 2048.0 * double(r) / (R - 1)));
    }

    @autoreleasepool {
        auto device = MTLCreateSystemDefaultDevice();
        if (!device) { cerr << "Metal unavailable\n"; return 3; }
        NSError* err = nil;
        NSString* source = [NSString stringWithContentsOfFile:@"solvers/z18_gpu_pt.metal"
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
        mt19937_64 swapRng(seed ^ 0x9e3779b97f4a7c15ULL);
        uniform_real_distribution<double> U01(0.0, 1.0);
        for (uint l = 0; l < ladders; l++) {
            int sp = baseSpread ? baseSpread : int((l & 3u) * 16u); // 0, 16, 32, 48 across ladders
            for (uint r = 0; r < R; r++) {
                uint i = l * R + r;
                rng.start();
                int w = 0;
                for (auto x : rng.a) w += popcount(x);
                while (w > targetW) {
                    int rr = rng.rng() % 18, cc = rng.rng() % 18;
                    if ((rng.a[rr] >> cc) & 1u) { rng.a[rr] &= ~(1u << cc); w--; }
                }
                while (w < targetW) {
                    int rr = rng.rng() % 18, cc = rng.rng() % 18;
                    if (!((rng.a[rr] >> cc) & 1u)) { rng.a[rr] |= 1u << cc; w++; }
                }
                auto b = transpose(rng.a);
                copy(b.begin(), b.end(), data[i].a + 18);
                copy(rng.a.begin(), rng.a.end(), data[i].a);
                copy(rng.a.begin(), rng.a.end(), data[i].best);
                data[i].low = data[i].energy = count44(rng.a);
                data[i].gap = 0;
                data[i].key = rng.rng();
                data[i].temp = temps[r];
                data[i].penalty = pens[r];
                data[i].spread = sp;
                data[i].maxGap = maxGap;
            }
        }
        cout << device.name.UTF8String << " PT seed " << seed << " ladders " << ladders
             << " (n=" << n << ") steps " << steps << " batch " << batch
             << " targetW " << targetW << " spread " << baseSpread << " maxGap " << maxGap << endl;
        int best = 10000000;
        double gpu = 0;
        long long swapAttempts = 0, swapAccepts = 0;
        auto start = Clock::now();
        uint round = 0;
        for (uint step = 0; step < steps && best; step += batch, round++) @autoreleasepool {
            uint len = min(steps - step, batch), args[2] = {step, len};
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

            // Check for new global best
            for (uint i = 0; i < n; i++) {
                if (data[i].low < best) {
                    check(data[i], targetW);
                    best = data[i].low;
                    writeGrid(grid(data[i].best), argv[5]);
                }
            }
            // Exact Metropolis replica exchange between adjacent temperatures (even/odd parity)
            uint parity = round & 1u;
            for (uint l = 0; l < ladders; l++) {
                uint base = l * R;
                for (uint r = parity; r + 1 < R; r += 2) {
                    Chain& c1 = data[base + r];
                    Chain& c2 = data[base + r + 1];
                    // Effective Hamiltonian H_r(x) = energy + (penalty/256)*gap
                    double e1_at1 = c1.energy + (c1.penalty / 256.0) * c1.gap;
                    double e2_at2 = c2.energy + (c2.penalty / 256.0) * c2.gap;
                    double e1_at2 = c1.energy + (c2.penalty / 256.0) * c1.gap;
                    double e2_at1 = c2.energy + (c1.penalty / 256.0) * c2.gap;
                    double delta = betas[r] * (e2_at1 - e1_at1) + betas[r + 1] * (e1_at2 - e2_at2);
                    swapAttempts++;
                    if (delta <= 0.0 || U01(swapRng) < exp(-delta)) {
                        // Swap configurations (a, energy, gap), keep (temp, penalty, spread, maxGap, best, low, key)
                        for (int k = 0; k < 36; k++) swap(c1.a[k], c2.a[k]);
                        swap(c1.energy, c2.energy);
                        swap(c1.gap, c2.gap);
                        swapAccepts++;
                    }
                }
            }
            if ((round & 31u) == 31u || step + len == steps || !best)
                cout << step + len << "/" << steps << " best " << best
                     << " swap% " << (100.0 * swapAccepts / max(1LL, swapAttempts))
                     << " GPU s " << gpu << " wall s " << elapsed(start) << endl;
        }
        for (uint i = 0; i < n; i++) check(data[i], targetW);
        cout << "PASS final recount" << endl;
    }
}
