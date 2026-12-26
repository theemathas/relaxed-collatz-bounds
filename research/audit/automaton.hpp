// Shared exact affine-map and forbidden-factor automaton.
#pragma once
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

void forbid(int k, U w) {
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
