"""Check A and B independently. Input is the output of search.cpp.
By default stdout is a certificate for Lean. The count summary goes to stderr.
"""
import os
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use assertions")

def windows():
    path = Path(os.environ['RELAXED_COLLATZ_UPSTREAM']) / 'windows.txt'
    oid = subprocess.check_output(['git', 'hash-object', path]).strip()
    assert oid == b'2ed42582c2e1d1ba53c78eae0d8fbb4917a21a37'
    table = []
    for line in path.read_text().splitlines():
        i, *ends = map(int, line.split())
        assert i == len(table) and len(ends) % 2 == 0
        table.append([(l+100, r+100) for l, r in zip(ends[::2], ends[1::2])])
    assert len(table) == 128
    return table

W = windows()

def prefixes(x, ups, downs, p=0, q=0):
    """All reached integers with their prefix counts, also for negative x."""
    yield x, p, q
    if ups:
        yield from prefixes(3*x+1, ups-1, downs, p+1, q)
    if downs and x % 2 == 0:
        yield from prefixes(x//2, ups, downs-1, p, q+1)

def start(x, k):
    # A shadow x means 3^i x + J is a multiple of 2^k.
    assert k >= 26
    i = 0
    while 3**i < 2**(k-26):
        i += 1
    if 3**i > 2**(k-26):
        i -= 1
    assert i >= 0 and (3**i - 1).bit_length() + 26 == k
    J = 3**i + (-3**i * (x+1)) % 2**k
    assert 2*J <= 5*3**i and (3**i*x+J) % 2**k == 0
    for a in range(max(i+1,12), k+1):
        for b in range(10,k+1):
            if 151*3**a <= 1000*2**b <= 2000*3**a:
                z, rem = divmod(3**a*x + 3**(a-i)*J, 2**b)
                z -= 1
                assert rem == 0 and z > 0 and z % 3 == 2
                for y,p,q in prefixes(x,2,2):
                    P, Q = 3**(a-p), 2**(b-q)
                    assert p+2 <= a and q+7 <= k
                    if 200*Q < 133*P:
                        continue
                    value = 200*(Q*z-P*y)
                    if any(l*P <= value <= r*P for l,r in W[y % 128]):
                        return i,J,a,b,p,q,2**q*y-3**p*x
    raise AssertionError((x,k))

def check_leaves(lines):
    """The depth of the next leaf determines whether to split the node."""
    record = next(lines, None)
    locals_checked, shadows_checked = 0, 0

    def visit(k, x):
        nonlocal record, locals_checked, shadows_checked
        assert record is not None and k <= 115
        depth, word = record.split()
        assert k <= int(depth) <= 115
        if k < int(depth):
            visit(k+1, x)
            visit(k+1, x+2**k)
            return
        if word == "S":
            print(k, *start(x,k))
            shadows_checked += 1
        else:
            a = word.count("U")
            assert a <= 80 and word.count("D") == k and len(word) == a+k
            y = x
            for op in word:
                if op == "U":
                    y = 3*y+1
                else:
                    assert y % 2 == 0
                    y //= 2
            c = 2**k*y - 3**a*x
            assert 2**k > 3**a and 0 <= c <= 3*(2**k - 3**a)
            # Least significant bit first. Up = 1, down = 0, end sentinel = 1.
            w = int('1'+word[::-1].translate(TABLE), 2)
            print(k, a, w)
            locals_checked += 1
        record = next(lines, None)

    visit(0,0)
    assert record is None
    print(f"A/B pass: {locals_checked} local words, {shadows_checked} shadows",
          file=sys.stderr)

TABLE = str.maketrans("UD", "10")

if __name__ == '__main__':
    check_leaves(sys.stdin)
