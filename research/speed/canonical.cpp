// Untrusted input generator for Bounds.SpeedCanonical.check.
// Adapt the sorted-offset search of ../audit/rewrites.cpp, dropping
// boundary arrays as soon as their last possible use is complete.
// The Lean proof checks all label, replacement and weight constraints
// independently. No optimality or search completeness is assumed.
#include "../audit/automaton.hpp"
#include <cassert>

namespace {
using Word = std::uint32_t;
constexpr int length = 31, ups = 18;
constexpr U downWeight = 67009, upWeight = 43600, scale = 100000;

struct Label {
    int k;
    Word word, replacement;
};
std::vector<Label> labels(1);

// Add a rejected suffix. Each state has a suffix label. A zero
// potential stores a larger word with the same affine key.
void record(int k, Word word, Word replacement) {
    int i = 0;
    for (int j = k-1; j >= 0; --j) {
        auto bit = (word >> j) & 1;
        if (trie[i].edge[bit] < 0) {
            trie[i].edge[bit] = static_cast<int>(trie.size());
            trie.emplace_back();
            labels.push_back({k-j, word >> j, 0});
        }
        i = trie[i].edge[bit];
    }
    trie[i].reject = true;
    labels[i].replacement = replacement;
}

struct Layer {
    std::vector<U> offsets;
    std::vector<Word> words;
};

Layer combine(const Layer& u, const Layer& d, int a, int b, U power) {
    Layer r;
    const int n = a+b;
    const auto bit = Word(1) << (n-1);
    const bool store = n < length;
    if (store) {
        r.offsets.reserve(u.words.size()+d.words.size());
        r.words.reserve(u.words.size()+d.words.size());
    }
    // Candidate c values are power+c' and 2*c', by prepending U
    // and D to already canonical words. At a tie, prefer U.
    std::size_t i = 0, j = 0, pos[2] = {};
    while (i < u.words.size() || j < d.words.size()) {
        const auto x = i < u.words.size() ? power + u.offsets[i] : UINT64_MAX;
        const auto y = j < d.words.size() ? 2*d.offsets[j] : UINT64_MAX;
        if (x == y) {
            // Only emit a redundant word if deleting its final
            // operation leaves a canonical prefix.
            const auto word = d.words[j++];
            auto last = word & 1;
            const auto c = last ? (y-(U(1)<<b))/3 : y;
            const auto& prev = last ? u : d;
            auto& p = pos[last];
            while (prev.offsets.at(p) < c) ++p;
            assert(prev.offsets[p] == c);
            if (prev.words[p] == (word >> 1))
                record(n, word, bit | u.words[i]);
        }
        if (x <= y) {
            if (store) {
                r.offsets.push_back(x);
                r.words.push_back(bit | u.words[i]);
            }
            ++i;
        } else {
            if (store) {
                r.offsets.push_back(y);
                r.words.push_back(d.words[j]);
            }
            ++j;
        }
    }
    return r;
}

void generate() {
    std::vector<Layer> row(length+1, Layer{{0},{0}});
    U t = 1;
    for (int a = 1; a <= ups; ++a) {
        row[0] = Layer{{(3*t-1)/2}, {(Word(1)<<a)-1}};
        for (int b = 1; b <= length-a; ++b)
            row[b] = combine(row[b],row[b-1],a,b,t);
        t *= 3;
    }
}

void propose() {
    const auto n = trie.size();
    std::vector<U> v(n,1000000000000ULL), next(n);
    for (int round = 0; round < 1000; ++round) {
        bool ok = true;
        for (std::size_t i = 0; i < n; ++i) {
            auto& s = trie[i];
            if (s.reject) {
                if (v[i]) ok = false;
                next[i] = 0;
            } else {
                U sum = downWeight*v[s.edge[0]] + upWeight*v[s.edge[1]];
                if (v[i] == 0 || sum > scale*v[i]) ok = false;
                next[i] = sum/scale + 1;
                if (next[i] > 100000000000000ULL)
                    throw std::runtime_error("oversized potential");
            }
        }
        if (ok) {
            std::cerr << "Canonical words, " << n << " states, round " << round << '\n';
            for (std::size_t i = 0; i < n; ++i) {
                auto [k,word,w] = labels[i];
                auto& s = trie[i];
                if (s.reject && !w)
                    throw std::runtime_error("no replacement");
                std::cout << k << ' ' << word << ' ' << v[i] << ' '
                          << (s.reject ? w : s.edge[0]) << ' '
                          << (s.reject ? 0 : s.edge[1]) << '\n';
            }
            return;
        }
        v.swap(next);
    }
    throw std::runtime_error("no potential found");
}
}

int main() {
    std::ios::sync_with_stdio(false);
    generate();
    transitions();
    propose();
}
