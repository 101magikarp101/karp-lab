#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#define main pair_main
#include "z18_pair_A.cpp"
#undef main
using ushort = uint16_t;
unsigned ctz(unsigned x) { return countr_zero(x); }
#include "z18_gpu_deg.metal"

Grid grid(const uint* p) { Grid a; copy(p, p + 18, a.begin()); return a; }
void writeGrid(const Grid& a, const char* path) {
    ofstream out(path);
    for (auto x : a) {
        for (int b = 17; b >= 0; b--) out << ((x >> b) & 1);
        out << "\n";
    }
}
void check(const DChain& s, const array<int, 18>& rdeg, const array<int, 18>& cdeg) {
    Grid a = grid(s.a), b = grid(s.best);
    if (transpose(a) != grid(s.a + 18) || count44(a) != s.energy || count44(b) != s.low) {
        cerr << "CHECK FAIL e=" << count44(a) << "/" << s.energy
             << " low=" << count44(b) << "/" << s.low << endl;
        abort();
    }
    Grid at = transpose(a), bt=transpose(b);
    for (int i = 0; i < 18; i++) {
        if (popcount(a[i]) != rdeg[i] || popcount(at[i]) != cdeg[i] || popcount(b[i]) != rdeg[i] || popcount(bt[i]) != cdeg[i]) {
            cerr << "DEG FAIL i=" << i << " r=" << popcount(a[i]) << "/" << rdeg[i]
                 << " c=" << popcount(at[i]) << "/" << cdeg[i] << endl;
            abort();
        }
    }
}
double elapsed(Clock::time_point start) {
    return chrono::duration<double>(Clock::now() - start).count();
}
// Construct an exact realization of (rdeg, cdeg) via Havel-Hakimi / Gale-Ryser greedy,
// then randomize with random 2x2 switches!
Grid makeRealization(const array<int, 18>& rdeg, const array<int, 18>& cdeg, mt19937_64& rng) {
    Grid a{};
    array<int, 18> rem = cdeg;
    for (int r = 0; r < 18; r++) {
        array<int, 18> ord; iota(ord.begin(), ord.end(), 0);
        stable_sort(ord.begin(), ord.end(), [&](int i, int j) { return rem[i] > rem[j]; });
        for (int k = 0; k < rdeg[r]; k++) {
            int c = ord[k];
            if (rem[c] <= 0) { cerr << "non-graphic degree sequence\n"; abort(); }
            a[r] |= 1u << c;
            rem[c]--;
        }
    }
    for (int it = 0; it < 2000; it++) {
        int r1 = rng() % 18, r2 = (r1 + 1 + rng() % 17) % 18;
        uint x1 = a[r1] & ~a[r2], x2 = a[r2] & ~a[r1];
        if (!x1 || !x2) continue;
        int n1 = popcount(x1), n2 = popcount(x2);
        int p1 = rng() % n1, p2 = rng() % n2;
        int c1 = 0, c2 = 0;
        for (uint t = x1; t; t &= t - 1) { if (!p1--) { c1 = countr_zero(t); break; } }
        for (uint t = x2; t; t &= t - 1) { if (!p2--) { c2 = countr_zero(t); break; } }
        uint m = (1u << c1) | (1u << c2);
        a[r1] ^= m; a[r2] ^= m;
    }
    return a;
}
array<int, 18> parseDeg(const string& name) {
    if (name == "197_d" || name == "197_e") {
        int k=name=="197_d"?1:2;
        array<int,18> d; d.fill(11);
        fill_n(d.begin(),k+1,10);
        fill_n(d.end()-k,k,12);
        return d;
    }
    if (name == "reg11") { array<int, 18> d; d.fill(11); return d; } // W=198
    if (name == "198_k3") return {10,10,10, 11,11,11,11,11,11,11,11,11,11,11,11, 12,12,12};
    if (name == "198_k4") return {10,10,10,10, 11,11,11,11,11,11,11,11,11,11, 12,12,12,12};
    if (name == "197_a")  return {10, 11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11}; // 10x1, 11x17
    if (name == "197_b")  return {10,10,10,10, 11,11,11,11,11,11,11,11,11,11,11, 12,12,12}; // 10x4, 11x11, 12x3
    if (name == "197_c")  return {10,10,10,10,10, 11,11,11,11,11,11,11,11,11, 12,12,12,12}; // 10x5, 11x9, 12x4
    if (name == "197_d")  return {10,10,10,10,10,10, 11,11,11,11,11,11,11, 12,12,12,12,12}; // 10x6, 11x7, 12x5
    if (name == "197_e")  return {10,10,10,10,10,10,10, 11,11,11,11,11, 12,12,12,12,12,12}; // 10x7, 11x5, 12x6
    if (name == "197_f")  return {10,10,10,10,10,10,10,10, 11,11,11, 12,12,12,12,12,12,12}; // 10x8, 11x3, 12x7
    if (name == "197_g")  return {10,10,10,10,10,10,10,10,10, 11, 12,12,12,12,12,12,12,12}; // 10x9, 11x1, 12x8
    if (name == "197_h")  return {10,10, 11,11,11,11,11,11,11,11,11,11,11,11,11,11,11, 12}; // 10x2, 11x15, 12x1
    if (name == "197_i")  return {10,10,10, 11,11,11,11,11,11,11,11,11,11,11,11,11, 12,12}; // 10x3, 11x13, 12x2
    if (name == "196_b")  return {10,10,10,10,10,10, 11,11,11,11,11,11,11,11, 12,12,12,12}; // 10x6, 11x8, 12x4
    cerr << "unknown deg profile: " << name << endl; abort();
}

int main(int argc, char** argv) {
    if (argc != 8) {
        cerr << "usage: gpu_deg <profile> <seed> <chains> <steps> <period> <baseT> <out>\n";
        return 2;
    }
    string prof = argv[1];
    uint64_t seed = stoull(argv[2]);
    uint n = stoul(argv[3]), steps = stoul(argv[4]), period = stoul(argv[5]), baseT = stoul(argv[6]);
    const char* outPath = argv[7];
    auto slash = prof.find('/');
    auto rdeg = parseDeg(prof.substr(0,slash));
    auto cdeg = slash==string::npos ? rdeg : parseDeg(prof.substr(slash+1));
    if(accumulate(rdeg.begin(),rdeg.end(),0)!=accumulate(cdeg.begin(),cdeg.end(),0)) return 2;
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) { cerr << "Metal unavailable\n"; return 3; }
        NSError* err = nil;
        NSString* src = [NSString stringWithContentsOfFile:@"solvers/z18_gpu_deg.metal"
                                                  encoding:NSUTF8StringEncoding error:&err];
        if (!src) { cerr << err.localizedDescription.UTF8String << "\n"; return 4; }
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:nil error:&err];
        if (!lib) { cerr << err.localizedDescription.UTF8String << "\n"; return 5; }
        id<MTLFunction> fn = [lib newFunctionWithName:@"runDeg"];
        id<MTLComputePipelineState> pipe = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (!pipe) { cerr << err.localizedDescription.UTF8String << "\n"; return 6; }
        id<MTLCommandQueue> queue = [dev newCommandQueue];

        vector<int> noise(4096);
        for (int i = 0; i < 4096; i++) noise[i] = int(llround(-log(-log((i + 0.5) / 4096.0)) * 256.0));
        vector<ushort> tOff(20, 0);
        vector<uint> tTab;
        for (uint d = 0; d <= 18; d++) {
            tOff[d] = ushort(tTab.size());
            for (uint k = 2; k < d; k++)
                for (uint j = 1; j < k; j++)
                    for (uint i = 0; i < j; i++)
                        tTab.push_back(i | (j << 5) | (k << 10));
        }
        tOff[19] = ushort(tTab.size());

        mt19937_64 rng(seed);
        vector<DChain> host(n);
        for (uint i = 0; i < n; i++) {
            Grid a = makeRealization(rdeg, cdeg, rng), at = transpose(a);
            copy(a.begin(), a.end(), host[i].a);
            copy(at.begin(), at.end(), host[i].a + 18);
            copy(a.begin(), a.end(), host[i].best);
            host[i].key = uint(rng());
            host[i].energy = host[i].low = count44(a);
        }

        id<MTLBuffer> cBuf = [dev newBufferWithBytes:host.data() length:host.size() * sizeof(DChain)
                                             options:MTLResourceStorageModeShared];
        id<MTLBuffer> nBuf = [dev newBufferWithBytes:noise.data() length:noise.size() * sizeof(int)
                                             options:MTLResourceStorageModeShared];
        id<MTLBuffer> toBuf = [dev newBufferWithBytes:tOff.data() length:tOff.size() * sizeof(ushort)
                                              options:MTLResourceStorageModeShared];
        id<MTLBuffer> ttBuf = [dev newBufferWithBytes:tTab.data() length:tTab.size() * sizeof(uint)
                                              options:MTLResourceStorageModeShared];

        cout << dev.name.UTF8String << " deg=" << prof << " seed=" << seed
             << " n=" << n << " steps=" << steps << " period=" << period << " baseT=" << baseT << endl;
        auto wall = Clock::now();
        double gpuS = 0;
        const uint chunk = 256;
        for (uint done = 0; done < steps; done += chunk) {
            uint take = min(chunk, steps - done);
            uint param[4] = {done, take, period, baseT};
            id<MTLCommandBuffer> cb = [queue commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:pipe];
            [enc setBuffer:cBuf offset:0 atIndex:0];
            [enc setBuffer:nBuf offset:0 atIndex:1];
            [enc setBytes:param length:sizeof(param) atIndex:2];
            [enc setBuffer:toBuf offset:0 atIndex:3];
            [enc setBuffer:ttBuf offset:0 atIndex:4];
            [enc dispatchThreadgroups:MTLSizeMake(n, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
            if (cb.status!=MTLCommandBufferStatusCompleted) return 7;
            gpuS += cb.GPUEndTime - cb.GPUStartTime;
            auto* out = (DChain*)cBuf.contents;
            uint best = 0;
            for (uint i = 1; i < n; i++) if (out[i].low < out[best].low) best = i;
            if ((done + take) % 16384 == 0 || done + take == steps || out[best].low == 0) {
                cout << (done + take) << "/" << steps << " best " << out[best].low
                     << " GPU s " << gpuS << " wall s " << elapsed(wall) << endl;
            }
            if (out[best].low == 0) {
                writeGrid(grid(out[best].best), outPath);
                break;
            }
        }
        auto* out = (DChain*)cBuf.contents;
        uint best = 0;
        for (uint i = 0; i < n; i++) {
            if (out[i].low < out[best].low) best = i;
            check(out[i], rdeg, cdeg);
        }
        writeGrid(grid(out[best].best), outPath);
        cout << "PASS final recount (best=" << out[best].low << ")" << endl;
    }
}
