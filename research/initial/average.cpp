// Minimum number of upward operations needed to perform k halvings.
// Each table is indexed by the input modulo 2^k.
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

int main() {
    vector<uint8_t> old(1, 0);
    for (unsigned k=1; k<=27; ++k) {
        unsigned mask = old.size()-1;
        vector<uint8_t> next(2*old.size());
        for (unsigned x=0; x<=mask; ++x) {
            // For 2x the first halving can be preceded by 0,2,4,... U's.
            // Each extra pair changes the post-halving value z to 9z+2.
            unsigned best = old[x], z = x;
            for (unsigned i=2; i<best; i+=2) {
                z = (9*z+2) & mask;
                best = min(best, i+old[z]);
            }
            next[2*x] = best;
        }
        for (unsigned x=1; x<next.size(); x+=2)
            next[x] = 1+next[(3*x+1)&(next.size()-1)];
        old.swap(next);
        uint64_t sum = accumulate(old.begin(), old.end(), uint64_t(0));
        cout << k << " " << sum << endl;
        if (k==27 && sum!=1505326150ULL) return 1;
    }
}
