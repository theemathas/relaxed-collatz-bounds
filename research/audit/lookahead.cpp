// Certificate for the drift per halving with K bits of lookahead.
// Build with g++ -O3 -std=c++17. No floating point or external inputs.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Potential = std::vector<int32_t>;
constexpr int32_t S = 1 << 20;

// Generate a candidate by value iteration. The search need not be trusted.
// All entries after t iterations are in [0,t*S] for 0 <= t <= 65.
Potential candidate(unsigned N) {
    Potential v(N), w(N);
    for (int t = 0; t < 65; ++t) {
        for (unsigned x = 0; x < N; x += 2)
            w[x] = (v[x/2]+v[x/2+N/2]+1)/2;
        bool changed;
        do {
            changed = false;
            for (unsigned x = 0; x < N; x += 2) {
                int32_t two = 2*S+w[(9*x+4)%N];
                if (two < w[x]) {
                    w[x] = two;
                    changed = true;
                }
            }
        } while (changed);
        for (unsigned x = 1; x < N; x += 2)
            w[x] = S+w[(3*x+1)%N];
        auto base = *std::min_element(w.begin(),w.end());
        for (auto& value : w) value -= base;
        v.swap(w);
    }
    return v;
}

// Check the potential directly using the one-operation inequalities.
void check(unsigned k, int64_t bound) {
    unsigned N = 1u << k;
    auto v = candidate(N);
    int64_t needed = 0;
    for (unsigned x = 0; x < N; ++x) {
        int64_t here = v[x];
        if (here >= S + int64_t(v[(3*x+1)%N])) continue;
        if (x%2) throw std::runtime_error("no legal action");
        int64_t sum = int64_t(v[x/2]) + v[x/2+N/2];
        needed = std::max(needed, sum-2*here);
    }
    if (needed > 2*bound) throw std::runtime_error("drift too high");
    std::cout << k << " bits: " << needed << '/' << 2*S << '\n';
}

int main() {
    check(18,418282);
    check(24,417543);
}
