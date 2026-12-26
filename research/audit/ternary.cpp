// Ternary lookahead for minimizing doubling and exception charges.
// Cost scale 30000. Validate a potential at every state with integers.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using Pair = std::array<int, 2>;

void verify(int penalty, int target) {
    constexpr int mod = 531441; // 3^12
    constexpr int d = 30000;
    std::vector<Pair> v(mod), next(mod), sum(mod/3);
    for (int iteration = 0; iteration <= 150; ++iteration) {
        for (int y = 1; y < mod/3; ++y)
            for (int p : {0,1})
                sum[y][p] = v[y][p] + v[y+mod/3][p] + v[y+2*mod/3][p];

        int maximum = -1000000000;
        for (int x = 1; x < mod; ++x) if (x%3) {
            Pair best{1000000000, 1000000000};
            int y = x;
            for (int b = 0; b <= 11; ++b) {
                if (y%9 == 4 || y%9 == 7) {
                    // State y after b doublings. The inverse up leads
                    // to y/3 by integer division, plus a uniform top trit.
                    int even = 3*b*d + sum[y/3][1];
                    best[0] = std::min(best[0], even);
                    best[1] = std::min(best[1], b ? even : 3*penalty + sum[y/3][0]);
                }
                y = 2*y % mod;
            }
            for (int p : {0,1}) {
                if (best[p] == 1000000000)
                    throw std::runtime_error("missing action");
                maximum = std::max(maximum, best[p] - 3*v[x][p]);
                // This averaging rule only proposes the next potential.
                next[x][p] = (best[p] + 3*v[x][p] + 3)/6;
            }
        }
        if (maximum < target) {
            std::cout << "penalty " << penalty << " iteration " << iteration
                      << " maximum " << maximum << '\n';
            return;
        }
        const int shift = next[1][0];
        for (int x = 1; x < mod; ++x) if (x%3)
            for (int p : {0,1}) {
                v[x][p] = next[x][p] - shift;
                if (v[x][p] < -10000000 || v[x][p] > 10000000)
                    throw std::runtime_error("potential too large");
            }
    }
    throw std::runtime_error("no certificate");
}

int main() {
    verify(0, 79650);      // 0.885
    verify(80000, 142200); // 1.58 with penalty 8/3
}
