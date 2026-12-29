#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#define main pair_main
#include "z18_pair_A.cpp"
#undef main
using ushort = uint16_t;
unsigned ctz(unsigned x) { return countr_zero(x); }
#include "z18_gpu_quot.metal"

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
void check(const QChain& s, int targetW) {
    Grid a = grid(s.a), b = grid(s.best);
    int w = 0, t = 0;
    for (int i = 0; i < 18; i++) { w += popcount(a[i]); t += popcount(b[i]); }
    if (w != s.weight || transpose(a) != grid(s.a + 18) ||
        count44(a) != s.energy || (s.low < 10000000 && (t < targetW || count44(b) != s.low))) {
        cerr << "CHECK FAIL w=" << w << "/" << s.weight
             << " t=" << t << "/" << targetW
             << " e=" << count44(a) << "/" << s.energy
             << " low=" << count44(b) << "/" << s.low
             << " tr=" << (transpose(a) == grid(s.a + 18)) << endl;
        abort();
    }
}
double elapsed(Clock::time_point start) {
    return chrono::duration<double>(Clock::now() - start).count();
}
vector<OrbitDef> buildOrbits(const string& name) {
    int par[324];
    for (int i = 0; i < 324; i++) par[i] = i;
    auto find = [&](int x) { while (par[x] != x) x = par[x] = par[par[x]]; return x; };
    auto uni = [&](int a, int b) { a = find(a); b = find(b); if (a != b) par[a] = b; };
    auto apply = [&](const array<int, 18>& pr, const array<int, 18>& pc) {
        for (int r = 0; r < 18; r++) for (int c = 0; c < 18; c++) uni(r * 18 + c, pr[r] * 18 + pc[c]);
    };
    auto applyT = [&]() {
        for (int r = 0; r < 18; r++) for (int c = 0; c < 18; c++) uni(r * 18 + c, c * 18 + r);
    };
    if (name == "k4_bench") {
        array<int, 18> g1 = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12, 14,15, 17,16};
        array<int, 18> g2 = {2,3,0,1, 6,7,4,5, 10,11,8,9, 12,13, 15,14, 17,16};
        apply(g1, g1); apply(g2, g2);
    } else if (name == "z3_3") {
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 13,14,12, 15,16,17};
        apply(g, g);
    } else if (name == "z3_3_sym") {
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 13,14,12, 15,16,17};
        apply(g, g); applyT();
    } else if (name == "z3_3_s3") {
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 13,14,12, 15,16,17};
        array<int, 18> s = {0,2,1, 3,5,4, 6,8,7, 9,11,10, 12,14,13, 15,17,16};
        apply(g, g); apply(s, s);
    } else if (name == "z3_0") {
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 13,14,12, 16,17,15};
        apply(g, g);
    } else if (name == "z3_6") {
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 12,13,14,15,16,17};
        apply(g, g);
    } else if (name == "z2_2") {
        array<int, 18> g = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12,15,14, 16,17};
        apply(g, g);
    } else if (name == "z2_4") {
        array<int, 18> g = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12, 14,15,16,17};
        apply(g, g);
    } else if (name == "z2_6") {
        array<int, 18> g = {1,0,3,2, 5,4,7,6, 9,8,11,10, 12,13,14,15,16,17};
        apply(g, g);
    } else if (name == "z2_2_sym") {
        array<int, 18> g = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12,15,14, 16,17};
        apply(g, g); applyT();
    } else if (name == "z2_4_sym") {
        array<int, 18> g = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12, 14,15,16,17};
        apply(g, g); applyT();
    } else if (name == "z4_2") {
        array<int, 18> g = {1,2,3,0, 5,6,7,4, 9,10,11,8, 13,14,15,12, 16,17};
        apply(g, g);
    } else if (name == "pol2") {
        array<int, 18> pi = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12,15,14, 16,17};
        for (int r = 0; r < 18; r++) for (int c = 0; c < 18; c++) uni(r * 18 + c, c * 18 + pi[r]);
    } else if (name == "k4_mixed") {
        array<int, 18> g1 = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12, 14,15, 16,17};
        array<int, 18> g2 = {2,3,0,1, 6,7,4,5, 10,11,8,9, 12,13, 15,14, 16,17};
        apply(g1, g1); apply(g2, g2);
    } else if (name == "c6_0") {
        array<int, 18> g = {1,2,3,4,5,0, 7,8,9,10,11,6, 13,14,15,16,17,12};
        apply(g, g);
    } else if (name == "k4_free_corner") {
        // k4_bench everywhere EXCEPT the 6x6 block [12..17]x[12..17] is completely free!
        array<int, 18> g1 = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12, 14,15, 17,16};
        array<int, 18> g2 = {2,3,0,1, 6,7,4,5, 10,11,8,9, 12,13, 15,14, 17,16};
        for (int r = 0; r < 18; r++) for (int c = 0; c < 18; c++) {
            if (r >= 12 && c >= 12) continue;
            uni(r * 18 + c, g1[r] * 18 + g1[c]);
            uni(r * 18 + c, g2[r] * 18 + g2[c]);
        }
    } else if (name == "k4_free_last2") {
        // k4_bench everywhere EXCEPT rows 16..17 and cols 16..17 are completely free!
        array<int, 18> g1 = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12, 14,15, 17,16};
        array<int, 18> g2 = {2,3,0,1, 6,7,4,5, 10,11,8,9, 12,13, 15,14, 17,16};
        for (int r = 0; r < 16; r++) for (int c = 0; c < 16; c++) {
            uni(r * 18 + c, g1[r] * 18 + g1[c]);
            uni(r * 18 + c, g2[r] * 18 + g2[c]);
        }
    } else if (name == "z2_2_4") {
        array<int, 18> pr = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12,15,14, 16,17};
        array<int, 18> pc = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12, 14,15,16,17};
        apply(pr, pc);
    } else if (name == "k4_a") {
        // 18 = 4+4 + 2+2+2+2 + 1+1
        array<int, 18> g1 = {1,0,3,2, 5,4,7,6, 9,8, 10,11, 13,12, 15,14, 16,17};
        array<int, 18> g2 = {2,3,0,1, 6,7,4,5, 8,9, 11,10, 13,12, 14,15, 16,17};
        apply(g1, g1); apply(g2, g2);
    } else if (name == "k4_b") {
        // 18 = 4+4 + 2+2+2 (one of each subgroup) + 1+1+1+1
        array<int, 18> g1 = {1,0,3,2, 5,4,7,6, 9,8, 10,11, 13,12, 14,15,16,17};
        array<int, 18> g2 = {2,3,0,1, 6,7,4,5, 8,9, 11,10, 13,12, 14,15,16,17};
        apply(g1, g1); apply(g2, g2);
    } else if (name == "k4_c") {
        // 18 = 4+4+4 + 2 + 1+1+1+1
        array<int, 18> g1 = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12, 14,15,16,17};
        array<int, 18> g2 = {2,3,0,1, 6,7,4,5, 10,11,8,9, 12,13, 14,15,16,17};
        apply(g1, g1); apply(g2, g2);
    } else if (name == "k4_d") {
        // 18 = 4 + 2*6 (two of each subgroup) + 1+1
        array<int, 18> g1 = {1,0,3,2, 5,4, 7,6, 8,9, 10,11, 13,12, 15,14, 16,17};
        array<int, 18> g2 = {2,3,0,1, 4,5, 6,7, 9,8, 11,10, 13,12, 15,14, 16,17};
        apply(g1, g1); apply(g2, g2);
    } else if (name == "s3_66321") {
        // S3: 6+6 + 3 + 2 + 1 = 18
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 13,14,12, 15,16, 17};
        array<int, 18> s = {3,5,4, 0,2,1, 9,11,10, 6,8,7, 12,14,13, 16,15, 17};
        apply(g, g); apply(s, s);
    } else if (name == "s3_633321") {
        // S3: 6 + 3+3+3 + 2 + 1 = 18
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 13,14,12, 15,16, 17};
        array<int, 18> s = {3,5,4, 0,2,1, 6,8,7, 9,11,10, 12,14,13, 16,15, 17};
        apply(g, g); apply(s, s);
    } else if (name == "s3_663111") {
        // S3: 6+6 + 3 + 1+1+1 = 18
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 13,14,12, 15,16,17};
        array<int, 18> s = {3,5,4, 0,2,1, 9,11,10, 6,8,7, 12,14,13, 15,16,17};
        apply(g, g); apply(s, s);
    } else if (name == "s3_662211") {
        // S3: 6+6 + 2+2 + 1+1 = 18
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 12,13, 14,15, 16,17};
        array<int, 18> s = {3,5,4, 0,2,1, 9,11,10, 6,8,7, 13,12, 15,14, 16,17};
        apply(g, g); apply(s, s);
    } else if (name == "z3_3_6") {
        // Asymmetric C3: 3 fixed rows, 6 fixed cols
        array<int, 18> pr = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 13,14,12, 15,16,17};
        array<int, 18> pc = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 12,13,14,15,16,17};
        apply(pr, pc);
    } else if (name == "z2_6_sym") {
        array<int, 18> g = {1,0,3,2, 5,4,7,6, 9,8,11,10, 12,13,14,15,16,17};
        apply(g, g); applyT();
    } else if (name == "z3_6_sym") {
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 12,13,14,15,16,17};
        apply(g, g); applyT();
    } else if (name == "z3_0_sym") {
        array<int, 18> g = {1,2,0, 4,5,3, 7,8,6, 10,11,9, 13,14,12, 16,17,15};
        apply(g, g); applyT();
    } else if (name == "z2_2_6") {
        array<int, 18> pr = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12,15,14, 16,17};
        array<int, 18> pc = {1,0,3,2, 5,4,7,6, 9,8,11,10, 12,13,14,15,16,17};
        apply(pr, pc);
    } else if (name == "z2_4_6") {
        array<int, 18> pr = {1,0,3,2, 5,4,7,6, 9,8,11,10, 13,12, 14,15,16,17};
        array<int, 18> pc = {1,0,3,2, 5,4,7,6, 9,8,11,10, 12,13,14,15,16,17};
        apply(pr, pc);
    } else { cerr << "unknown sym: " << name << endl; abort(); }

    vector<OrbitDef> res;
    int id[324]; fill(id, id + 324, -1);
    for (int i = 0; i < 324; i++) {
        int r = find(i);
        if (id[r] == -1) { id[r] = res.size(); res.push_back({}); }
        auto& o = res[id[r]];
        if (o.len >= 6) { cerr << "orbit too large\n"; abort(); }
        o.cells[o.len++] = ushort(i);
    }
    if (res.size() > 192) { cerr << "too many orbits: " << res.size() << endl; abort(); }
    return res;
}

int main(int argc, char** argv) {
    if (argc != 8) {
        cerr << "usage: gpu_quot sym targetW seed n steps period out\n";
        return 2;
    }
    string sym = argv[1];
    int targetW = stoi(argv[2]);
    uint seed = stoul(argv[3]), n = stoul(argv[4]), steps = stoul(argv[5]), period = stoul(argv[6]);
    auto orbits = buildOrbits(sym);
    uint numOrbits = orbits.size();

    @autoreleasepool {
        auto device = MTLCreateSystemDefaultDevice();
        if (!device) { cerr << "Metal unavailable\n"; return 3; }
        NSError* err = nil;
        NSString* source = [NSString stringWithContentsOfFile:@"solvers/z18_gpu_quot.metal"
                                                     encoding:NSUTF8StringEncoding error:&err];
        if (!source) { NSLog(@"%@", err); return 3; }
        auto lib = [device newLibraryWithSource:source options:nil error:&err];
        if (!lib) { NSLog(@"%@", err); return 3; }
        auto p = [device newComputePipelineStateWithFunction:[lib newFunctionWithName:@"walkQuot"] error:&err];
        if (!p || p.threadExecutionWidth != 32) { NSLog(@"%@", err); return 3; }
        auto queue = [device newCommandQueue];
        auto states = [device newBufferWithLength:n * sizeof(QChain) options:MTLResourceStorageModeShared];
        auto table = [device newBufferWithLength:4096 * sizeof(int) options:MTLResourceStorageModeShared];
        auto obuf = [device newBufferWithLength:numOrbits * sizeof(OrbitDef) options:MTLResourceStorageModeShared];
        memcpy(obuf.contents, orbits.data(), numOrbits * sizeof(OrbitDef));
        auto noise = (int*)table.contents;
        for (int i = 0; i < 4096; i++) noise[i] = lround(-256 * log(-log((i + .5) / 4096.)));

        auto data = (QChain*)states.contents;
        memset(data, 0, n * sizeof(QChain));
        mt19937_64 rng(seed);
        vector<int> perm(numOrbits);
        iota(perm.begin(), perm.end(), 0);
        for (uint i = 0; i < n; i++) {
            shuffle(perm.begin(), perm.end(), rng);
            int w = 0;
            for (int idx : perm) {
                if (w + orbits[idx].len <= targetW) {
                    data[i].on[idx >> 5] |= 1u << (idx & 31);
                    w += orbits[idx].len;
                    for (int k = 0; k < orbits[idx].len; k++) {
                        int rc = orbits[idx].cells[k];
                        int r = rc / 18, c = rc % 18;
                        data[i].a[r] |= 1u << c;
                        data[i].a[18 + c] |= 1u << r;
                    }
                }
            }
            data[i].weight = w;
            data[i].energy = count44(grid(data[i].a));
            data[i].low = (w >= targetW) ? data[i].energy : 10000000;
            if (w >= targetW) copy(data[i].a, data[i].a + 18, data[i].best);
            data[i].key = uint(rng());
        }
        cout << device.name.UTF8String << " quot=" << sym << " orbits=" << numOrbits
             << " W=" << targetW << " seed=" << seed << " n=" << n
             << " steps=" << steps << " period=" << period << endl;
        uint batch = clamp(262144u / n, 8u, 256u);
        uint packed = (uint(targetW) << 16) | numOrbits;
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
            [enc setBuffer:obuf offset:0 atIndex:2];
            [enc setBytes:args length:sizeof(args) atIndex:3];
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
                    writeGrid(grid(data[i].best), argv[7]);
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
