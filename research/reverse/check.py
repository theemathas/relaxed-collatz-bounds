"""Two exact finite checks for reverse descent. No third-party modules."""
from fractions import Fraction as F
from pathlib import Path
import os


def local():
    # At precision k the input y ranges over one unit class mod 3**k.
    # Each retained (p,c) after k-1 inverse ups maps y to
    # (p*y-c)/3**(k-1), a unit. p is a power of two.
    frontier = {1: {(1, 0)}, 2: {(1, 0)}}
    local_leaves = shadows = nodes = 0
    for k in range(1, 61):
        m = 3**k
        nxt = {}
        nodes += len(frontier)
        for y, words in frontier.items():
            if k >= 12:
                q = 1 << ((3**(k-12)).bit_length()-1)
                p = (y*q) % m
                if q <= 2*p <= 5*q:
                    shadows += 1
                    continue

            for t in (y, y+m, y+2*m):
                options = set()
                for p, c in words:
                    # Prepend e doublings to the next inverse up.
                    # p, c below include the doublings so far.
                    while p <= 256*m:
                        a = c + m//3
                        if (p*t-a) % (3*m) in (m, 2*m):
                            if 5*a <= 12*(m-p):
                                break
                            if a <= 256*m and p*128 >= m:
                                options.add((p, a))
                        p *= 2
                        c *= 2
                    else:
                        continue
                    # A successful local word, so stop this child.
                    local_leaves += 1
                    break
                else:
                    if not options:
                        raise ArithmeticError(("no continuation", k, t))
                    nxt[t] = options
        if not nxt:
            print("last frontier depth", k, "nodes inspected", nodes)
            print("local leaves", local_leaves, "shadow leaves", shadows)
            return
        frontier = nxt
    raise ArithmeticError("surviving inverse branches")


def covers(lo, hi, intervals):
    end = lo
    for a, b in sorted(intervals):
        if a <= end:
            end = max(end, b)
    if end < hi:
        raise ArithmeticError(("uncovered after", end, "before", hi))


def replace():
    # Read the external windows as closed intervals for the offset C.
    path = Path(os.environ["RELAXED_COLLATZ_UPSTREAM"]) / "windows.txt"
    windows = {}
    for line in path.read_text().splitlines():
        row, *v = map(int, line.split())
        windows[row] = [(F(100+a, 200), F(100+b, 200))
                        for a, b in zip(v[::2], v[1::2])]

    # u = 2**ceil(k log2 3) / 3**k, v = u*d.
    # Choose j = k-a, l = ceil(k log2 3)-b. Then r = f*u.
    choices = [(j, F(3**j, 2**l)) for j in range(1, 6) for l in range(10)]
    covers(F(1, 2), F(5),
           [((1+a)/f, (1+b)/f) for _, f in choices for a, b in windows[1]])
    print("switch cover verified")

    # m, additional inverse ups, additional doublings
    suffixes = [(1, 0, 0), (2, 0, 0), (4, 0, 0), (5, 0, 0),
                (2, 1, 1), (4, 1, 0), (5, 3, 3)]
    strips = []
    for j, f in choices:
        for m, i, s in suffixes:
            if i >= j:
                continue
            lo = max(F(1), F(133, 200)/f)
            hi = min(F(2), F(999, 1000)*F(3**i, 2**s)/f)
            if lo < hi:
                for a, b in windows[m]:
                    strips.append((lo, hi, (m+a)/f, (m+b)/f))

    cuts = sorted({F(1), F(2)} | {x for row in strips for x in row[:2]})
    for l, h in zip(cuts, cuts[1:]):
        covers(F(5, 2)*l, F(481, 100)*h,
               [(a, b) for lo, hi, a, b in strips if lo <= l and h <= hi])
    print("success cover verified with", len(strips), "strips in", len(cuts)-1, "slices")


if __name__ == "__main__":
    replace()
    local()

