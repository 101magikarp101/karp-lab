#pragma once
#include <algorithm>
#include <bit>
#include <bitset>
#include <iostream>
#include <vector>
#include <cstdlib>
using namespace std;
using U = unsigned;
using W = unsigned long long;
constexpr int N = 13;
struct State {
    W a[N][3] = {};
};
struct Row {
    U mask;
    State s;
};
inline bool join(const State &x, const State &y, State *out = nullptr) {
    for (int i=0; i<N; ++i) {
        auto a=x.a[i], b=y.a[i];
        if ((a[0]&b[2]) | (a[1]&b[1]) | (a[2]&b[0])) return false;
    }
    if (out) for (int i=0; i<N; ++i) {
        auto a=x.a[i], b=y.a[i];
        auto c=out->a[i];
        c[0]=a[0]|b[0];
        c[1]=a[1]|b[1]|(a[0]&b[0]);
        c[2]=a[2]|b[2]|(a[1]&b[0])|(a[0]&b[1]);
    }
    return true;
}
