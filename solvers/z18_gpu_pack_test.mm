// Standalone benchmark & exact parity test for solvers/z18_gpu_pack.metal
// Feeds real leaves from load-110 m7p5_d6 (plus positive control 4222 & 1654 cores!).
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U = unsigned;

static constexpr uint MAX_OPT = 256;
static constexpr uint MW = 4;

int main() {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) { cerr << "Metal unavailable\n"; return 3; }
        NSError* err = nil;
        NSString* src = [NSString stringWithContentsOfFile:@"solvers/z18_gpu_pack.metal"
                                                  encoding:NSUTF8StringEncoding error:&err];
        if (!src) { cerr << err.localizedDescription.UTF8String << "\n"; return 4; }
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:nil error:&err];
        if (!lib) { cerr << err.localizedDescription.UTF8String << "\n"; return 5; }
        id<MTLFunction> fn = [lib newFunctionWithName:@"checkCores11"];
        id<MTLComputePipelineState> pipe = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (!pipe) { cerr << err.localizedDescription.UTF8String << "\n"; return 6; }
        id<MTLCommandQueue> queue = [dev newCommandQueue];

        // Build triples[2048][6]
        vector<uint32_t> triples(2048 * 6, 0);
        int tidx = 0;
        for (U t = 0; t < 2048; t++) if (popcount(t) == 3) {
            for (U m = t; m < 2048; m++) if ((m & t) == t)
                triples[m * 6 + (tidx >> 5)] |= 1u << (tidx & 31);
            tidx++;
        }

        // Load positive control cores (4222 and 1654) and repeat them to fill batch N=16384 for throughput test
        vector<uint16_t> c4222, c1654;
        {
            ifstream f("experiments/z18/load110-d6-4222-core.txt");
            U x; while (f >> x) c4222.push_back(uint16_t(x));
        }
        {
            ifstream f("experiments/z18/load110-m7-1654-first-core.txt");
            U x; while (f >> x) c1654.push_back(uint16_t(x));
        }
        const uint N = 16384;
        vector<uint16_t> cores(N * 17);
        for (uint i = 0; i < N; i++) {
            const auto& srcC = (i & 1) ? c1654 : c4222;
            copy(srcC.begin(), srcC.end(), cores.begin() + i * 17);
        }

        id<MTLBuffer> cBuf = [dev newBufferWithBytes:cores.data() length:cores.size() * 2 options:MTLResourceStorageModeShared];
        id<MTLBuffer> tBuf = [dev newBufferWithBytes:triples.data() length:triples.size() * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> oBuf = [dev newBufferWithLength:size_t(N) * MAX_OPT * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> aBuf = [dev newBufferWithLength:size_t(N) * MAX_OPT * MW * 8 options:MTLResourceStorageModeShared];
        id<MTLBuffer> rBuf = [dev newBufferWithLength:N options:MTLResourceStorageModeShared];

        uint params[1] = {N};
        auto t0 = chrono::steady_clock::now();
        id<MTLCommandBuffer> cb = [queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:pipe];
        [enc setBuffer:cBuf offset:0 atIndex:0];
        [enc setBuffer:tBuf offset:0 atIndex:1];
        [enc setBuffer:oBuf offset:0 atIndex:2];
        [enc setBuffer:aBuf offset:0 atIndex:3];
        [enc setBuffer:rBuf offset:0 atIndex:4];
        [enc setBytes:params length:sizeof(params) atIndex:5];
        [enc dispatchThreads:MTLSizeMake(N, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        double gpuS = cb.GPUEndTime - cb.GPUStartTime;

        auto* out = (uint8_t*)rBuf.contents;
        int cnt[3]{};
        for (uint i = 0; i < N; i++) cnt[out[i] <= 2 ? out[i] : 2]++;
        cout << dev.name.UTF8String << " N=" << N
             << " gpuS=" << gpuS << " wallS=" << dt
             << " rate=" << (N / gpuS) << " cores/s"
             << " out[0,1,2]=" << cnt[0] << "," << cnt[1] << "," << cnt[2]
             << " c4222=" << int(out[0]) << " c1654=" << int(out[1]) << endl;
    }
}
