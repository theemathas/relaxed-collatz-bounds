// Local alternative, Section 2A. Prints every residue handled by a shadow.
// Each (a,c) after b halvings stands for x -> (3^a*x+c)/2^b.
// Multiplication involving x can wrap only where low bits are wanted.
// Stored offsets are exact. Pruning only discards candidate paths.
#include <algorithm>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using U = __uint128_t;
struct Node {
    U x;
    vector<pair<int,U>> states;
};

int main() {
    constexpr int T = 26;
    U p[81] = {1};
    int bits[81] = {};
    for (int i=1; i<=80; ++i) {
        p[i] = p[i-1]*3;
        for (U r=p[i]; r; r>>=1) ++bits[i];
    }
    vector<Node> live = {{0,{{0,0}}}};
    for (int b=1; b<=115; ++b) {
        U q = U(1)<<b;
        int i=0;
        while (bits[i]+T<b) ++i;
        vector<Node> next;
        for (auto &parent : live) for (int j=0; j<2; ++j) {
            U x = parent.x + U(j)*(q>>1);
            U extra = (-p[i]*(x+1)) & (q-1);
            if (bits[i]+T==b && 2*extra<=3*p[i]) {
                cout << i << " ";
                for (int k=b-1; k>=0; --k) cout << int((x>>k)&1);
                cout << "\n";
                continue;
            }

            vector<pair<int,U>> states;
            bool win=false;
            for (auto [a,c] : parent.states) {
                // At b-1 halvings the b-th bit of the numerator gives parity.
                if ((p[a]*x+c)&(q>>1)) {
                    if (a>=80 || c>(~U(0)-(q>>1))/3) continue;
                    ++a;
                    c=3*c+(q>>1);
                }
                // D is legal. Try it now and after pairs of U steps.
                while (a<=80 && bits[a]<=b+10) {
                    if (p[a]<q && c<=3*(q-p[a])) {
                        win=true;
                        break;
                    }
                    states.emplace_back(a,c);
                    if (c>(~U(0)-(q<<1))/9) break;
                    a+=2;
                    c=9*c+(q<<1);
                }
                if (win) break;
            }
            if (win) continue;
            if (states.empty()) return 1;
            sort(states.begin(),states.end());
            states.erase(unique(states.begin(),states.end()),states.end());
            next.push_back({x,move(states)});
        }
        live.swap(next);
        if (live.empty()) {
            cout << "PASS T=26 b=" << b << endl;
            return 0;
        }
    }
    return 1;
}
