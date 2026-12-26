// Phase-rectangle sweep for Section 2D. The driver verify.py sends 10^9-scaled
// integers. Only inward-rounded intervals are accepted as coverage.
#include <algorithm>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using I = long long;
using Windows = vector<pair<I,I>>;
constexpr I S = 1000000000, top = 8*S;

struct Parameter {
    I zLo, zHi; // bounds on 2^b/3^a
    I m, required; // target shift and lower bound on R
};
struct Strip {
    I shiftHi, shiftLo, cap;
    int table;
};
vector<Parameter> params;
vector<I> cuts;
vector<Windows> tables;
I calls = 0;

bool check(I t, I u, int depth) {
    ++calls;
    vector<Strip> strips;
    for (auto [zLo,zHi,m,required] : params) {
        // Enclose the full range of R on this interval of phases.
        I lo = zLo * (__int128)t / S;
        I hi = (zHi * (__int128)u + S-1) / S;
        if (lo < max(cuts[0], required)) continue;
        int i = upper_bound(cuts.begin(), cuts.end(), lo) - cuts.begin() - 1;
        I cap = (m == 1 && lo < 1001*S/1000) ? 5*S/2 : top;
        strips.push_back({hi*m, lo*m, cap, i});
    }

    // Given coverage up to p, find a guaranteed interval reaching furthest
    // to the right. A window [L,H] contributes [L+m*hi,H+m*lo].
    I p = S;
    while (p < top) {
        I q = p;
        for (auto [a,b,cap,i] : strips) {
            const auto &w = tables[i];
            if (cap<=q || a>p || w.empty() || b+w.back().second<=q) continue;
            // Windows are disjoint, sorted by both left and right endpoint.
            auto it = upper_bound(w.begin(), w.end(), pair<I,I>{p-a,100*S});
            if (it!=w.begin()) q = max(q, min(cap,b+prev(it)->second));
        }
        if (q == p) break;
        p = q;
    }
    if (p >= top) return true;
    if (depth == 0) {
        cout << 0 << " " << calls << " " << t << " " << p << endl;
        return false;
    }
    I mid = (t+u)/2;
    return check(t,mid,depth-1) && check(mid,u,depth-1);
}

int main() {
    int n, count;
    if (!(cin >> n >> count)) return 1;
    params.resize(n);
    cuts.resize(count);
    tables.resize(count);
    for (auto &p : params) cin >> p.zLo >> p.zHi >> p.m >> p.required;
    for (auto &c : cuts) cin >> c;
    int depth;
    while (cin >> depth) {
        for (auto &w : tables) {
            cin >> n;
            w.resize(n);
            for (auto &p : w) cin >> p.first >> p.second;
        }
        if (!cin) return 1;
        calls = 0;
        if (check(S,2*S,depth)) cout << 1 << " " << calls << endl;
    }
}
