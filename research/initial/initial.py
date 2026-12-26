"""Verify the initial-shadow transition using the paper's windows.

Run ./emit >hits && python3 initial.py, with windows.txt.
"""
import sys
import os
from pathlib import Path

W = []
for line in (Path(os.environ["RELAXED_COLLATZ_UPSTREAM"]) / "windows.txt").read_text().splitlines():
    fields = list(map(int, line.split()))
    if fields:
        assert len(W) == fields[0] and len(fields) % 2 == 1
        W.append([(l + 100, h + 100) for l, h in zip(fields[1::2], fields[2::2])])
assert len(W) == 128


def witness(i, x, k, threshold):
    # x = -J/3^i modulo 2^k.
    J = 3**i + (-3**i * (x + 1)) % 2**k
    assert 2 * J <= 5 * 3**i and k >= 9
    # The normalized offset for the full word must be d - R.
    # Remove a legal prefix (p, q, c) and test the suffix via Proposition 1.2.
    stack = [(0, 0, 0)]
    while stack:
        p, q, c = stack.pop()
        y = (3**p * x + c) >> q
        if p < 2:
            stack.append((p + 1, q, 3*c + 2**q))
        if q < 2 and y % 2 == 0:
            stack.append((p, q + 1, c))
        for a in range(max(i + 1, 12), k + 4):
            for b in range(max(10, (3**a).bit_length() - 3),
                           min(k + 1, (3**a).bit_length() + 2)):
                if not threshold * 3**a <= 1000 * 2**b <= 2000 * 3**a:
                    continue
                if 200 * 2**b * 3**p < 133 * 3**a * 2**q:
                    continue
                numerator = 200 * ((J * 3**(a-i) - 2**b) * 3**p - 3**a * c)
                denominator = 3**a * 2**q
                for l, h in W[y % 128]:
                    if l * denominator <= numerator <= h * denominator:
                        return (a, b, p, q, c)
    raise ValueError(f"Uncovered shadow {i=} {x=} {k=}")


def solve(path, threshold=151):
    lines = Path(path).read_text().splitlines()
    assert len(lines) > 1 and lines[-1].startswith('PASS ')
    T = int(lines[-1].split()[1].split('=')[1])
    for line in lines[:-1]:
        i, bits = line.split()
        i = int(i)
        assert T == 26 and len(bits) == (3**i - 1).bit_length() + T
        witness(i, int(bits, 2), len(bits), threshold)
    print(f"PASS for {len(lines)-1} shadows and R >= {threshold}/1000")


if __name__ == '__main__':
    solve(sys.argv[1] if len(sys.argv) > 1 else "hits")
