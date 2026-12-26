// Exact finite samples of the two recurrences in experiment.md.
// Compile with ordinary assertions enabled. No floating point comparisons.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using u64 = uint64_t;
using wide = unsigned __int128;
constexpr unsigned B = 23;
static_assert(B <= 23);
wide pow3[2 * B + 1];

void envelope() {
  struct State {
    u64 num;             // 3^q (2 D_b - 1)
    unsigned char q, a;  // least up count for D_b, least up count for any path
  };
  std::vector<State> previous{{1, 0, 0}};
  std::cout << "bits  maxlag  first  #lag1  #lag2  #skips  firstskip\n";
  for (unsigned b = 1; b <= B; ++b) {
    const unsigned size = 1u << b;
    std::vector<State> current(size);
    unsigned maxlag = 0, first = 0, skips = 0, firstskip = 0;
    std::vector<unsigned> histogram(b + 1);
    for (unsigned n = 0; n < size; ++n) {
      wide best = 0;
      unsigned q = 0, a = b;
      unsigned y = ((n & 1u) ? 3 * n + 1 : n) / 2;
      for (unsigned m = n & 1u; m <= b; m += 2) {
        y &= size / 2 - 1;
        auto z = previous[y];
        a = std::min(a, m + z.a);
        const wide num = 2 * wide(z.num) + pow3[z.q];
        const unsigned r = m + z.q;
        const unsigned e = std::max(q, r);
        const wide left = num * pow3[e - r], right = best * pow3[e - q];
        if (left > right || (left == right && r < q)) {
          best = num;
          q = r;
        }
        y = 9 * y + 2;
      }
      assert(a <= q && q <= b && best <= UINT64_MAX);
      current[n] = {u64(best), (unsigned char)q, (unsigned char)a};
      ++histogram[q - a];
      if (q - a > maxlag) {
        maxlag = q - a;
        first = n;
      }
      auto z = previous[n & (size / 2 - 1)];
      const unsigned e = std::max(q, unsigned(z.q));
      const wide old = wide(z.num) * pow3[e - z.q], now = best * pow3[e - q];
      assert(old <= now);
      const wide residue = wide(2 * n + 1) * pow3[z.q] + z.num;
      if (old < now && (residue & (2 * size - 1)) == 0) {
        if (skips == 0) firstskip = n;
        ++skips;
      }
    }
    std::cout << b << " " << maxlag << " " << first << " "
              << histogram[1] << " " << (b >= 2 ? histogram[2] : 0)
              << " " << skips << " " << firstskip << "\n";
    previous = std::move(current);
  }
}

void one_digit() {
  constexpr unsigned bits = 28;
  std::vector<uint16_t> cost(1u << (bits - 1));
  std::cout << "bits  maxcost  first\n";
  for (unsigned b = 2; b <= bits; ++b) {
    unsigned maxcost = 0, first = 0;
    for (unsigned n = (1u << (b - 1)) + 1; n < (1u << b); n += 2) {
      const unsigned k = __builtin_ctz(n + 1);
      unsigned p = 0;
      while (pow3[p + 1] <= (1u << (k - 1))) ++p;
      const unsigned next = ((n + 1) >> k) * pow3[p];
      assert(next < n && (next & 1u));
      const unsigned c = k + cost[next / 2];
      assert(c <= UINT16_MAX);
      cost[n / 2] = c;
      if (c > maxcost) {
        maxcost = c;
        first = n;
      }
    }
    std::cout << b << " " << maxcost << " " << first << "\n";
  }
}

int main() {
  pow3[0] = 1;
  for (unsigned i = 1; i <= 2 * B; ++i) pow3[i] = 3 * pow3[i - 1];
  one_digit();
  envelope();
}

