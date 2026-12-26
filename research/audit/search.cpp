// Untrusted DFS generator for the local alternative. Pipe into local.py.
// A line contains b followed by a word, or b followed by S for a shadow.
// x is the smallest nonnegative member of the current residue class.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>

using Nat = __uint128_t;
Nat power[81];

struct State {
    Nat y;                // actual endpoint at the current representative x
    Nat c;                // numerator offset, only used to prune the search
    int a;
    State const* parent;  // previous halving, in the caller's immutable vector
};

void print_path(State const& v) {
    if (v.parent) {
        print_path(*v.parent);
        for (int i = v.parent->a; i < v.a; ++i) std::cout.put('U');
        std::cout.put('D');
    }
}

bool shadow(Nat x, Nat q) {
    for (Nat p : power) {
        if (p << 26 > q) break;
        if (p << 27 > q && 2*((-p * (x+1)) % q) <= 3*p) return true;
    }
    return false;
}

void visit(int b, Nat x, std::vector<State> const& parents) {
    const Nat q = Nat(1) << b;
    if (shadow(x,q)) {
        std::cout << b << " S\n";
        return;
    }
    std::vector<State> next;
    for (auto const& v : parents) {
        Nat y = v.y + (x >= q/2 ? power[v.a] : 0);
        Nat c = v.c;
        for (int a = v.a; a <= 80 && power[a] < (q << 10); ++a) {
            if (y%2 == 0) {
                State w{y/2,c,a,&v};
                if (power[a] < q && c <= 3*(q-power[a])) {
                    std::cout << b << ' ';
                    print_path(w);
                    std::cout.put('\n');
                    return;
                }
                next.push_back(w);
            }
            if (c > (Nat(1) << 122)) break;
            y = 3*y+1;
            c = 3*c+q/2;
        }
    }
    if (b >= 115 || next.empty()) throw std::runtime_error("unresolved node");
    std::sort(next.begin(), next.end(), [](auto const& p, auto const& r) {
        return p.a < r.a || (p.a == r.a && p.y < r.y);
    });
    next.erase(std::unique(next.begin(),next.end(),[](auto const& p, auto const& r) {
        return p.a == r.a && p.y == r.y;
    }), next.end());
    visit(b+1,x,next);
    visit(b+1,x+q,next);
}

int main() {
    std::ios::sync_with_stdio(false);
    power[0] = 1;
    for (int i = 1; i <= 80; ++i) power[i] = 3*power[i-1];
    std::vector<State> root{{0,0,0,nullptr}};
    visit(1,0,root);
    visit(1,1,root);
}
