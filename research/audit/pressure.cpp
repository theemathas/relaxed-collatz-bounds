// Read proposed rewrites. Verify their affine maps and an integer
// potential bounding the weight of all words with no forbidden factor.
#include <utility>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
struct Node {
    int edge[2] = {-1,-1};
    int fail = 0;
    bool reject = false;
};
std::vector<Node> trie(1);

std::pair<int,U> map_of(int k, U w) {
    int b = 0;
    U c = 0;
    while (k--) {
        if ((w >> k) & 1) c = 3*c+(U(1)<<b);
        else ++b;
    }
    return {b,c};
}

void forbid(int k, U w, U replacement) {
    if (k < 1 || k > 32 || w >= replacement || replacement >= (U(1)<<k) ||
        map_of(k,w) != map_of(k,replacement))
        throw std::runtime_error("invalid rewrite");
    int u = 0;
    while (k--) {
        int bit = (w >> k) & 1;
        if (trie[u].edge[bit] < 0) {
            if (trie.size() > 2000000) throw std::runtime_error("trie too large");
            trie[u].edge[bit] = trie.size();
            trie.emplace_back();
        }
        u = trie[u].edge[bit];
    }
    trie[u].reject = true;
}

void transitions() {
    std::vector<int> queue{0};
    for (std::size_t i = 0; i < queue.size(); ++i) {
        int u = queue[i], f = trie[u].fail;
        if (trie[f].reject) trie[u].reject = true;
        for (int bit : {0,1}) {
            int next = u ? trie[f].edge[bit] : 0;
            auto& v = trie[u].edge[bit];
            if (v < 0) v = next;
            else {
                trie[v].fail = next;
                queue.push_back(v);
            }
        }
    }
}

U weight(Node const& s, std::vector<U> const& v) {
    return 67287*v[s.edge[0]] + 43000*v[s.edge[1]];
}

int main() {
    int k;
    U w, r;
    while (std::cin >> k >> w >> r) forbid(k,w,r);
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
