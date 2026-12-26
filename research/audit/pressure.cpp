// Read proposed rewrites. Verify their affine maps and an integer
// potential bounding the weight of all words with no forbidden factor.
#include "automaton.hpp"

U weight(Node const& s, std::vector<U> const& v) {
#ifdef REVERSE_SPEED
    return 61809*v[s.edge[0]] + 48500*v[s.edge[1]];
#else
    return 67287*v[s.edge[0]] + 43000*v[s.edge[1]];
#endif
}

int main() {
    int k;
    U w, r;
    while (std::cin >> k >> w >> r) {
        if (k < 1 || k > 32 || w >= r || r >= (U(1)<<k) ||
            map_of(k,w) != map_of(k,r))
            throw std::runtime_error("invalid rewrite");
        forbid(k,w);
    }
    transitions();
    auto n = trie.size();
    std::cout << "states " << n << std::endl;
    std::vector<U> v(n,1000000000000ULL), next(n);
    for (int i = 1; i <= 2000; ++i) {
        bool success = true;
        for (std::size_t j = 0; j < n; ++j) {
            U t = weight(trie[j],v);
            if (trie[j].reject) {
                if (v[j] != 0) success = false;
                next[j] = 0;
            } else {
                if (v[j] == 0 || t > 100000*v[j]) success = false;
                next[j] = t/100000+1;
                if (next[j] > 100000000000000ULL)
                    throw std::runtime_error("potential too large");
            }
        }
        if (success) {
            std::cout << "verified at " << i << '\n';
            return 0;
        }
        v.swap(next);
    }
    throw std::runtime_error("no certificate");
}
