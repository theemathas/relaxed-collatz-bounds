// Bidirectional search for 17895. See sharp.md for the bounds.
// GNU C++17. No floating point. Scratch space about 2 GiB.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = __uint128_t;
using List = std::vector<Integer>;
constexpr int upLimit = 37;
constexpr int total = 111;
constexpr int cut = 45;
using Layer = std::array<List, upLimit + 1>;

// A layer at time t stores sorted distinct vertices for each U count,
// starting either forward at 17895 or backward at 1.
Layer step(const Layer& old, int t, bool forward) {
    Layer result;
    for (int a = 0; a <= upLimit; ++a) {
        List& out = result[a];
        const List& u = old[a ? a-1 : 0];
        const List& d = old[a];
        auto i = a ? u.begin() : u.end();
        auto j = d.begin();

        // Merge two increasing streams. Zero indicates we need to read
        // the next positive value, infinity marks an exhausted stream.
        constexpr Integer infinity = Integer(1) << 120;
        Integer up = 0, down = 0;
        while (true) {
            while (!up) {
                if (i == u.end()) {
                    up = infinity;
                    break;
                }
                Integer x = *i++;
                if (forward) up = 3*x + 1;
                else if (x >= 4 && x%3 == 1) up = (x-1)/3;
            }
            while (!down) {
                if (j == d.end()) {
                    down = infinity;
                    break;
                }
                Integer x = *j++;
                if (!forward) down = 2*x;
                else if (x%2 == 0) down = x/2;
            }
            Integer next = std::min(up, down);
            if (next == infinity) break;
            // No vertex larger than this can reach 1 in time.
            if (forward && next > (Integer(1) << (total-t))) break;
            out.push_back(next);
            if (next == up) up = 0;
            if (next == down) down = 0;
        }
    }
    return result;
}

bool intersect(const List& left, const List& right) {
    auto i = left.begin();
    auto j = right.begin();
    while (i != left.end() && j != right.end()) {
        if (*i < *j) ++i;
        else if (*j < *i) ++j;
        else return true;
    }
    return false;
}

std::size_t count(const Layer& entries) {
    std::size_t n = 0;
    for (const auto& row : entries) n += row.size();
    return n;
}

int main() {
    Layer front, back;
    front[0].push_back(17895);
    back[0].push_back(1);
    for (int i = 1; i <= cut; ++i) front = step(front, i, true);
    std::cout << "Forward " << cut << ' ' << count(front) << '\n';
    for (int j = 1; j <= total-cut; ++j) {
        back = step(back, j, false);
        int length = cut+j;
        if (length < total-2) continue;
        std::cout << "Backward " << j << ' ' << count(back) << '\n';
        for (int a = 0; 3*a <= length; ++a)
            for (int c = 0; 3*(a+c) <= length; ++c)
                if (intersect(front[a], back[c])) {
                    std::cout << "Intersection at length " << length << '\n';
                    return 1;
                }
    }
    std::cout << "No qualifying intersection\n";
}
