#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#define main pair_main
#include "z18_pair_A.cpp"
#undef main
using uchar = uint8_t;
unsigned ctz(unsigned x) { return countr_zero(x); }
#include "z18_gpu_gls.metal"

Grid grid(const uint* p) { Grid a; copy(p, p + 18, a.begin()); return a; }
void writeGrid(const Grid& a, const char* path) {
    ofstream out(path);
    for (auto x : a) { for (int b = 17; b >= 0; b--) out << ((x >> b) & 1); out << "\n"; }
}
void check(const GLSChain& s, int targetW) {
    Grid a = grid(s.a), b = grid(s.best);
    int w = 0, t = 0;
    for (int i = 0; i < 18; i++) { w += popcount(a[i]); t += popcount(b[i]); }
    if (w != targetW - s.gap || s.gap < 0 || s.gap > 6 || t != targetW ||
        transpose(a) != grid(s.a + 18) || count44(a) != s.energy || count44(b) != s.low)
        abort();
}
double elapsed(Clock::time_point start) { return chrono::duration<double>(Clock::now() - start).count(); }

int main(int argc, char** argv) {
    if (argc < 7 || argc > 8) {
        cerr << "usage: gpu_gls seed n steps period out targetW [penScale]\n";
        return 2;
    }
    uint seed = stoul(argv[1]), n = stoul(argv[2]), steps = stoul(argv[3]), period = stoul(argv[4]);
    int targetW = stoi(argv[6]);
    uint penScale = argc == 8 ? stoul(argv[7]) : 0;
    @autoreleasepool {
        auto device = MTLCreateSystemDefaultDevice();
        if (!device) { cerr << "Metal unavailable\n"; return 3; }
        NSError* err = nil;
        NSString* source = [NSString stringWithContentsOfFile:@"solvers/z18_gpu_gls.metal"
                                                     encoding:NSUTF8StringEncoding error:&err];
        if (!source) { NSLog(@"%@", err); return 3; }
        auto lib = [device newLibraryWithSource:source options:nil error:&err];
        if (!lib) { NSLog(@"%@", err); return 3; }
        auto p = [device newComputePipelineStateWithFunction:[lib newFunctionWithName:@"walkGLS"] error:&err];
        if (!p || p.threadExecutionWidth != 32) { NSLog(@"%@", err); return 3; }
        auto queue = [device newCommandQueue];
        auto states = [device newBufferWithLength:n * sizeof(GLSChain) options:MTLResourceStorageModeShared];
        auto table = [device newBufferWithLength:4096 * sizeof(int) options:MTLResourceStorageModeShared];
        auto noise = (int*)table.contents;
        for (int i = 0; i < 4096; i++) noise[i] = lround(-256 * log(-log((i + .5) / 4096.)));
        auto tbuf = [device newBufferWithLength:816 * 4 options:MTLResourceStorageModeShared];
        auto tptr = (uint8_t*)tbuf.contents;
        int tidx = 0;
        for (int k = 2; k < 18; k++)
            for (int j = 1; j < k; j++)
                for (int i = 0; i < j; i++) {
                    tptr[4 * tidx + 0] = i; tptr[4 * tidx + 1] = j; tptr[4 * tidx + 2] = k; tptr[4 * tidx + 3] = 0;
                    tidx++;
                }
        auto data = (GLSChain*)states.contents;
        memset(data, 0, n * sizeof(GLSChain));
        Search rng;
        rng.rng.seed(seed);
        for (uint i = 0; i < n; i++) {
            rng.start();
            int w = 0;
            for (auto x : rng.a) w += popcount(x);
            while (w > targetW) { int r = rng.rng() % 18, c = rng.rng() % 18; if ((rng.a[r] >> c) & 1u) { rng.a[r] &= ~(1u << c); w--; } }
            while (w < targetW) { int r = rng.rng() % 18, c = rng.rng() % 18; if (!((rng.a[r] >> c) & 1u)) { rng.a[r] |= 1u << c; w++; } }
            auto b = transpose(rng.a);
            copy(b.begin(), b.end(), data[i].a + 18);
            copy(rng.a.begin(), rng.a.end(), data[i].a);
            copy(rng.a.begin(), rng.a.end(), data[i].best);
            data[i].low = data[i].energy = count44(rng.a);
            data[i].key = rng.rng();
        }
        cout << device.name.UTF8String << " GLS seed " << seed << " n " << n << " steps " << steps
             << " period " << period << " targetW " << targetW << " penScale " << penScale << endl;
        uint batch = clamp(4194304u / n, 64u, 1024u);
        int best = 10000000;
        double gpu = 0;
        auto start = Clock::now();
        for (uint step = 0; step < steps && best; step += batch) @autoreleasepool {
            uint len = min(steps - step, batch), args[4] = {step, len, period, penScale};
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
                if (data[i].low < best) {
                    check(data[i], targetW);
                    best = data[i].low;
                    writeGrid(grid(data[i].best), argv[5]);
                }
            }
            if ((step / batch) % 16 == 15 || step + len == steps || !best)
                cout << step + len << "/" << steps << " best " << best << " GPU s " << gpu
                     << " wall s " << elapsed(start) << endl;
        }
        for (uint i = 0; i < n; i++) check(data[i], targetW);
        cout << "PASS final recount" << endl;
    }
}
