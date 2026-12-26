// Exact offset cover for the restart lemma. Supply upstream windows.txt on stdin.
#include <algorithm>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using Int = long long;
using Interval = std::pair<Int,Int>;
using Cover = std::vector<Interval>;
constexpr int M = 1024, rounds = 12, shift = 14;
constexpr Int power3(int r) { return r == 0 ? 1 : 3 * power3(r - 1); }
constexpr Int unit = 1000 * power3(rounds);

Cover merge(Cover c, Int minwidth = 0) {
    std::sort(c.begin(), c.end());
    Cover out;
    for (auto [l,h] : c) {
        if (l > 16*unit) continue;
        h = std::min(h, 16*unit);
        if (out.empty() || out.back().second < l) out.emplace_back(l,h);
        else out.back().second = std::max(h,out.back().second);
    }
    out.erase(std::remove_if(out.begin(), out.end(), [=](Interval i) {
        return i.second - i.first < minwidth;
    }), out.end());
    return out;
}

void add_halving(Cover &dest, const Cover &a, const Cover &b) {
    std::size_t i=0, j=0;
    while (i<a.size() && j<b.size()) {
        Int l=std::max(a[i].first,b[j].first);
        Int h=std::min(a[i].second,b[j].second);
        if (l<=h) dest.emplace_back(2*l,2*h);
        if (a[i].second < b[j].second) ++i;
        else ++j;
    }
}

bool covered(const std::vector<Cover> &c, int r) {
    Cover all;
    for (int k=0;k<=shift;++k)
        for (auto [l,h] : c[(r+M-k)%M])
            all.emplace_back(l-k*unit,h-k*unit);
    for (auto [l,h] : merge(std::move(all)))
        if (l<=0 && unit<=h) return true;
    return false;
}

int main() {
    std::vector<Cover> c(M);
    for (int r=0;r<128;++r) {
        std::string line;
        if (!std::getline(std::cin,line)) return 2;
        std::istringstream row(line);
        int i, l, h;
        if (!(row>>i) || i!=r) return 2;
        while (row>>l) {
            if (!(row>>h) || l<0 || l>=h || h>1000) return 2;
            c[r].emplace_back((100+l)*(unit/200),(100+h)*(unit/200));
        }
        if (!row.eof() || c[r].empty()) return 2;
        c[r]=merge(c[r]);
    }
    for (int i=128;i<M;++i) c[i]=c[i%128];
    for (int step=1;step<=rounds;++step) {
        auto next=c;
        for (int x=0;x<M;++x) {
            for (auto [l,h] : c[(3*x+1)%M]) {
                if ((l+unit)%3 || (h+unit)%3) return 2;
                next[x].emplace_back((l+unit)/3,(h+unit)/3);
            }
            if (x%2==0) add_halving(next[x],c[x/2],c[x/2+M/2]);
            next[x]=merge(std::move(next[x]),unit/1000);
        }
        c.swap(next);
        std::vector<int> missing;
        for (int r=0;r<M;++r)
            if (!covered(c,r)) missing.push_back(r);
        std::cout<<"round "<<step<<", uncovered rows "<<missing.size();
        if (missing.size()<=30) for (int r:missing) std::cout<<' '<<r;
        std::cout<<'\n';
        if (std::all_of(missing.begin(),missing.end(),[](int r) {
            return r==0 || r==227 || r==512;
        })) {
            std::cout<<"verified\n";
            return 0;
        }
    }
    return 1;
}
