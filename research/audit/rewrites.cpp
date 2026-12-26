// Generate equivalent binary operation words by merging sorted offsets.
// D=0, U=1, first operation in the highest bit. Prefer U at first difference.
// Output k, rejected word, replacement word. Input/output counts fit 32 bits
// and offsets fit 64 bits for k <= 32.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint32_t;
using L = std::uint64_t;

struct List {
    std::vector<L> c;
    std::vector<U> w;
    void add(L x, U y) {
        c.push_back(x);
        w.push_back(y);
    }
};

List merge(List const& u, List const& d, int a, int b, L t) {
    // u = S(a-1,b), d = S(a,b-1), t = 3^(a-1).
    const int k = a+b;
    const U up = U(1) << (k-1);
    List r;
    r.c.reserve(u.w.size()+d.w.size());
    r.w.reserve(u.w.size()+d.w.size());
    std::size_t i = 0, j = 0, prefix[2] = {};
    while (i < u.w.size() || j < d.w.size()) {
        L left = i < u.w.size() ? t+u.c[i] : UINT64_MAX;
        L right = j < d.w.size() ? 2*d.c[j] : UINT64_MAX;
        if (left == right) {
            // D followed by d.w[j] is redundant. Skip it if a proper
            // prefix was already redundant, checking the prefix of size k-1.
            U bit = d.w[j]&1;
            L y = bit ? (right-(L(1)<<b))/3 : right;
            auto const& old = bit ? u : d;
            auto& p = prefix[bit];
            while (old.c.at(p) < y) ++p;
            assert(old.c[p] == y);
            if (old.w[p] == (d.w[j]>>1))
                std::cout << k << ' ' << d.w[j] << ' ' << (up | u.w[i]) << '\n';
            ++j;
        }
        if (left <= right) r.add(left, up|u.w[i++]);
        else r.add(right, d.w[j++]);
    }
    return r;
}

int main() {
    std::ios::sync_with_stdio(false);
    constexpr int K = 30;
    std::array<List,K+1> row;
    for (auto& list : row) list.add(0,0);
    L t = 1;
    for (int a = 1; a <= K; ++a) {
        row[0].c[0] = (3*t-1)/2;
        row[0].w[0] = 2*row[0].w[0]+1;
        for (int b = 1; b <= K-a; ++b)
            row[b] = merge(row[b],row[b-1],a,b,t);
        row[K-a] = {};
        t *= 3;
    }
}
