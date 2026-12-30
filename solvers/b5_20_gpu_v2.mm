// Host driver for SIMDgroup-cooperative Metal GPU SA v2 (single + hinge + 2-switch).
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

struct Params {
    uint32_t N;
    uint32_t steps;
    uint32_t mode;
    uint32_t nChains;
    float tStart;
    float tMin;
    uint32_t seedBase;
    uint32_t useInit;
    uint32_t moveMode;
};

int main(int argc, char** argv) {
    uint32_t N = 46, nChains = 2048, steps = 200000, rounds = 6, mode = 0, seed = 42, moveMode = 1;
    float tStart = 2.0f, tMin = 0.02f;
    string initPath = "", outPath = "runs/b5_20/best_gpu_v2.txt";
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--n" && i + 1 < argc) N = stoul(argv[++i]);
        else if (a == "--chains" && i + 1 < argc) nChains = stoul(argv[++i]);
        else if (a == "--steps" && i + 1 < argc) steps = stoul(argv[++i]);
        else if (a == "--rounds" && i + 1 < argc) rounds = stoul(argv[++i]);
        else if (a == "--mode" && i + 1 < argc) mode = stoul(argv[++i]);
        else if (a == "--movemode" && i + 1 < argc) moveMode = stoul(argv[++i]);
        else if (a == "--tstart" && i + 1 < argc) tStart = stof(argv[++i]);
        else if (a == "--tmin" && i + 1 < argc) tMin = stof(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = stoul(argv[++i]);
        else if (a == "--init" && i + 1 < argc) initPath = argv[++i];
        else if (a == "--out" && i + 1 < argc) outPath = argv[++i];
    }

    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) { cerr << "Metal unavailable\n"; return 3; }
        NSError* err = nil;
        NSString* src = [NSString stringWithContentsOfFile:@"solvers/b5_20_gpu_v2.metal"
                                                  encoding:NSUTF8StringEncoding error:&err];
        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:nil error:&err];
        if (!lib) { cerr << "Metal compile error: " << err.localizedDescription.UTF8String << "\n"; return 4; }
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"sa_book_ramsey_v2"] error:&err];
        id<MTLCommandQueue> queue = [dev newCommandQueue];

        id<MTLBuffer> adjBuf = [dev newBufferWithLength:size_t(nChains) * 64 * 8 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bestAdjBuf = [dev newBufferWithLength:size_t(nChains) * 64 * 8 options:MTLResourceStorageModeShared];
        id<MTLBuffer> bestCostBuf = [dev newBufferWithLength:size_t(nChains) * 4 options:MTLResourceStorageModeShared];

        uint64_t* adjPtr = (uint64_t*)adjBuf.contents;
        uint64_t* bestAdjPtr = (uint64_t*)bestAdjBuf.contents;
        int32_t* bestCostPtr = (int32_t*)bestCostBuf.contents;

        bool hasInit = false;
        if (!initPath.empty()) {
            ifstream f(initPath);
            uint64_t baseAdj[64]{};
            string line;
            uint32_t r = 0;
            while (r < N && getline(f, line)) {
                uint32_t c = 0;
                for (char ch : line) {
                    if (ch == '0' || ch == '1') {
                        if (ch == '1') baseAdj[r] |= (1ULL << c);
                        c++;
                    }
                }
                if (c == N) r++;
            }
            if (r == N) {
                hasInit = true;
                for (uint32_t ch = 0; ch < nChains; ch++)
                    for (uint32_t i = 0; i < N; i++)
                        adjPtr[size_t(ch) * 64 + i] = baseAdj[i];
                cout << "Loaded seed " << initPath << " into all " << nChains << " chains\n";
            }
        }

        int globalBest = 1000000;
        auto wall0 = chrono::steady_clock::now();
        for (uint32_t rd = 0; rd < rounds; rd++) {
            auto r0 = chrono::steady_clock::now();
            Params P{N, steps, mode, nChains, tStart, tMin, seed + rd * 1000003u, (hasInit || rd > 0) ? 1u : 0u, moveMode};
            id<MTLCommandBuffer> cb = [queue commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
            [enc setComputePipelineState:pso];
            [enc setBuffer:adjBuf offset:0 atIndex:0];
            [enc setBuffer:bestCostBuf offset:0 atIndex:1];
            [enc setBuffer:bestAdjBuf offset:0 atIndex:2];
            [enc setBytes:&P length:sizeof(P) atIndex:3];
            [enc dispatchThreadgroups:MTLSizeMake(nChains, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
            [enc endEncoding];
            [cb commit];
            [cb waitUntilCompleted];

            int rdBest = 1000000;
            uint32_t bestIdx = 0;
            for (uint32_t ch = 0; ch < nChains; ch++) {
                if (bestCostPtr[ch] < rdBest) { rdBest = bestCostPtr[ch]; bestIdx = ch; }
            }
            double dt = chrono::duration<double>(chrono::steady_clock::now() - r0).count();
            double rate = (double(nChains) * double(steps)) / dt / 1e9;
            cout << "round " << rd << " dt=" << dt << "s rate=" << rate << "B moves/s"
                 << " rdBest=" << rdBest << " globalBest=" << min(globalBest, rdBest) << endl;

            if (rdBest < globalBest) {
                globalBest = rdBest;
                ofstream f(outPath);
                for (uint32_t i = 0; i < N; i++) {
                    uint64_t row = bestAdjPtr[size_t(bestIdx) * 64 + i];
                    for (uint32_t j = 0; j < N; j++) f << ((row >> j) & 1ULL);
                    f << '\n';
                }
                if (globalBest == 0) {
                    cout << "!!! GPU v2 FOUND 0-COST WITNESS FOR N=" << N << " !!!" << endl;
                    break;
                }
            }
            vector<pair<int, uint32_t>> rank(nChains);
            for (uint32_t ch = 0; ch < nChains; ch++) rank[ch] = {bestCostPtr[ch], ch};
            partial_sort(rank.begin(), rank.begin() + min(32u, nChains), rank.end());
            uint32_t nElite = min(32u, nChains);
            for (uint32_t ch = 0; ch < nChains; ch++) {
                uint32_t srcIdx = rank[ch % nElite].second;
                for (uint32_t i = 0; i < N; i++)
                    adjPtr[size_t(ch) * 64 + i] = bestAdjPtr[size_t(srcIdx) * 64 + i];
            }
        }
        double tot = chrono::duration<double>(chrono::steady_clock::now() - wall0).count();
        cout << "GPU v2 DONE N=" << N << " total=" << tot << "s globalBest=" << globalBest << endl;
    }
    return 0;
}
