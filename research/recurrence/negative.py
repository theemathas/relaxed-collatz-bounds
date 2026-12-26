"""Finite ordinary 3x-1 orbit closures, branching at even inputs.

Run with python3 -B research/recurrence/negative.py (assertions enabled).
No external inputs, no cutoff, no overflow and no assumption on other orbits.
"""

from fractions import Fraction


def verify():
    seen = set()
    front = {1}
    best = Fraction(1)
    sizes = (2, 7, 40, 351, 3119, 32937, 360284)
    for e, size in enumerate(sizes):
        following = set()
        cycles = []
        for start in sorted(front):
            x = start
            index = {}
            walk = []
            while x not in seen:
                index[x] = len(walk)
                seen.add(x)
                walk.append(x)
                if x % 2:
                    x = 3 * x - 1
                else:
                    if e + 1 < len(sizes):
                        following.add(3 * x - 1)
                    x //= 2
            if x in index:
                cycle = walk[index[x]:]
                a = sum(y % 2 for y in cycle)
                b = len(cycle) - a
                best = min(best, Fraction(a, b))
                cycles.append((min(cycle), a, b))
        assert len(seen) == size
        assert cycles == ([(1, 1, 1)] if e == 0 else
                          [(5, 2, 3)] if e == 1 else
                          [(17, 7, 11)] if e == 2 else [])
        print(e, size, max(seen), best, cycles)
        front = following - seen


if __name__ == "__main__":
    verify()
