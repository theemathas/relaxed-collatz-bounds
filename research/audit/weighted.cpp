// Reverse exception pressure. Codes and affine maps are in forward
// letter order, which does not change run charges.
#include "automaton.hpp"
#include <algorithm>
#include <array>
#include <iostream>

struct Word {
    std::pair<int,U> map;
    U code;
};

int charge(U word) {
    int p = 0, e = 0;
    for (; word; word >>= 1) {
        if (word&1) { e += p; p ^= 1; }
        else p = 0;
    }
    return e;
}

void generate() {
    std::vector<bool> bad(1, false);
    for (int k = 1; k <= 22; ++k) {
        U size = U(1)<<k;
        std::vector<bool> next(size, true);
        std::vector<Word> words;
        for (U x = 0; x < size; ++x)
            if (!bad[x>>1] && !bad[x%(size/2)])
                words.push_back({map_of(k,x),x});
        std::sort(words.begin(), words.end(),
                  [](Word a, Word b) { return a.map < b.map; });

        for (std::size_t i = 0, j; i < words.size(); i = j) {
            j = i+1;
            while (j < words.size() && words[i].map == words[j].map) ++j;
            // Keep one best replacement for each surrounding run parity.
            for (U left : {0,1}) for (U right : {0,1}) {
                std::pair<int,U> best{k+3,0};
                for (std::size_t h = i; h < j; ++h) {
                    U x = words[h].code;
                    U context = (left<<(k+1)) + (x<<1) + right;
                    best = std::min(best, std::make_pair(charge(context), x));
                }
                next[best.second] = false;
            }
            for (std::size_t h = i; h < j; ++h)
                if (next[words[h].code]) forbid(k, words[h].code);
        }
        bad.swap(next);
    }
}

int main() {
    generate();
    transitions();
    auto n = trie.size();
    std::cout << "states " << n << std::endl;
    std::vector<std::array<U,2>> v(n,{100000000000ULL,100000000000ULL}), next(n);
    for (int i = 1; i <= 2000; ++i) {
        bool success = true;
        for (std::size_t j = 0; j < n; ++j) for (int p : {0,1}) {
            Node const& s = trie[j];
            if (s.reject) {
                if (v[j][p] != 0) success = false;
                next[j][p] = 0;
            } else {
                U t = 35127*v[s.edge[0]][0] + (p ? 2450 : 175000)*v[s.edge[1]][1-p];
                if (v[j][p] == 0 || t > 100000*v[j][p]) success = false;
                next[j][p] = t/100000+1;
                if (next[j][p] > 10000000000000ULL)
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
