// One 32-lane SIMD group per chain. The CPU also compiles these integer
// helpers to check the exact trajectory, including tie breaks.
#ifdef __METAL_VERSION__
#include <metal_stdlib>
using namespace metal;
#define SHARED threadgroup
#define TABLE device
#else
#define SHARED
#define TABLE
#endif
struct Chain {
    uint a[36],best[18],key;
    int energy,low,gap;
};
uint mix32(uint x) {
    x=(x^(x>>16))*0x7feb352du;
    x=(x^(x>>15))*0x846ca68bu;
    return x^(x>>16);
}
uint pick(uint bits,uint rnd) {
    if(!bits) return 0;
    uint skip=rnd%popcount(bits);
    for(uint j=0;j<skip;j++) bits&=bits-1;
    return bits&-bits;
}
int triples(uint k) { return int(k*(k-1)*(k-2)/6); }
// Optional reward for degrees ten and twelve. Keep d outside
// [10,12] costly to avoid concentrating the entire deficit.
int degreeCost(int d) {
    int e=abs(d-11);
    return e<=1 ? -e : 3*(e-1);
}
struct Move { uint mask; int delta,change,score; };
Move propose(SHARED const Chain& s,TABLE const int* noise,uint random,
             uint r,uint lane,int temp,int penalty,int spread) {
    uint z=mix32(random+lane),line=s.a[r];
    uint x=pick(line,z&65535),y=pick(262143^line,z>>16);
    if(lane==0 || !x || !y) x=y=0;
    else if(lane<=3 && s.gap<4) y=0;
    else if(lane>=29 && s.gap>0) x=0;
    SHARED const uint* col=s.a+(r<18?18:0);
    uint loss=x?col[ctz(x)]&~(1u<<(r%18)):0;
    uint gain=y?col[ctz(y)]:0;
    int delta=0;
    // Each affected rectangle uses three unchanged ones on this line
    // and three other lines common to all four positions.
    for(uint a=line^x;a;a&=a-1) {
        uint first=col[ctz(a)];
        for(uint b=a&(a-1);b;b&=b-1) {
            uint pair=first&col[ctz(b)];
            for(uint c=b&(b-1);c;c&=c-1) {
                uint common=pair&col[ctz(c)];
                delta+=triples(popcount(common&gain))-triples(popcount(common&loss));
            }
        }
    }
    int change=int(x!=0)-int(y!=0);
    int value=256*clamp(delta,-10000,10000)+penalty*change+
              temp*noise[mix32(z)>>20]/256;
    if(spread) {
        int d=popcount(line);
        int diff=degreeCost(d-change)-degreeCost(d);
        if(x) {
            int old=popcount(col[ctz(x)]);
            diff+=degreeCost(old-1)-degreeCost(old);
        }
        if(y) {
            int old=popcount(col[ctz(y)]);
            diff+=degreeCost(old+1)-degreeCost(old);
        }
        value+=spread*diff;
    }
    return {x|y,delta,change,32*value+int(lane)};
}
void applyMove(SHARED Chain& s,uint r,Move m) {
    s.a[r]^=m.mask;
    for(uint x=m.mask;x;x&=x-1) s.a[(r<18?18:0)+ctz(x)]^=1u<<(r%18);
    s.energy+=m.delta;
    s.gap+=m.change;
    if(!s.gap && s.energy<s.low) {
        s.low=s.energy;
        for(int i=0;i<18;i++) s.best[i]=s.a[i];
    }
}
#ifdef __METAL_VERSION__
kernel void walk(device Chain* chains [[buffer(0)]],
                 device const int* noise [[buffer(1)]],
                 constant uint4& args [[buffer(2)]],
                 uint id [[threadgroup_position_in_grid]],
                 uint lane [[thread_index_in_threadgroup]]) {
    threadgroup Chain s;
    if(!lane) s=chains[id];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for(uint j=0;j<args.y;j++) {
        uint step=args.x+j,base=s.key+step*33u;
        uint r=mix32(base)%36u;
        int phase=int((step%args.z)*256u/args.z);
        Move m=propose(s,noise,base+1,r,lane,316-phase,1792+7*phase,int(args.w));
        int winner=simd_min(m.score);
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if(m.score==winner) applyMove(s,r,m);
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if(!lane) chains[id]=s;
}
#endif
