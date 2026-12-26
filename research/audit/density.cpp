// Check the fixed-depth mean using Bellman relaxation.
#include <algorithm>
#include <stdexcept>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using std::uint32_t;
using std::uint64_t;
constexpr unsigned K = 27;
using Counts = std::vector<unsigned char>;

Counts extend(Counts const& prev) {
    const uint32_t N = 2 * prev.size();
    Counts f(N);
    for (uint32_t x = 0; x < N; x += 2)
        f[x] = prev[x/2];
    // On an even x one can halve or do two consecutive U's.
    // Iterate the relaxation to stationarity, then fill odd rows.
    bool changed;
    do {
        changed = false;
        for (uint32_t x = 0; x < N; x += 2) {
            auto cand = 2 + f[(9*x+4)%N];
            if (cand < f[x]) {
                f[x] = cand;
                changed = true;
            }
        }
    } while (changed);
    for (uint32_t x = 1; x < N; x += 2)
        f[x] = 1+f[(3*x+1)%N];
    return f;
}

int main() {
    Counts f{0};
    for (unsigned i = 1; i <= K; ++i) {
        f = extend(f);
        uint64_t a = std::accumulate(f.begin(),f.end(),uint64_t(0));
        std::cout << i << ' ' << a << '\n';
        if (i == K && a != 1505326150)
            throw std::runtime_error("incorrect total");
    }
}
