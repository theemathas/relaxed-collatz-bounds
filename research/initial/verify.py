"""Extra finite checks for the relaxed Collatz running time. Run from this directory."""
import subprocess
from fractions import Fraction as F
from initial import solve, W

def merge(intervals):
    out = []
    for left, right in sorted(intervals):
        if left >= right:
            continue
        if not out or left > out[-1][1]:
            out.append([left, right])
        else:
            out[-1][1] = max(out[-1][1], right)
    return out

def paths(x, A, B):
    """Reachable states, with counts and offset c, from signed integer x."""
    todo = {(x, 0, 0, 0)}
    while todo:
        y, a, b, c = todo.pop()
        yield y, a, b, c
        if a < A:
            todo.add((3*y + 1, a+1, b, 3*c + 2**b))
        if b < B and y % 2 == 0:
            todo.add((y//2, a, b+1, c))

def intervals(x, A, B):
    """Allowed normalized offsets C and required lower bound on R after prefixing."""
    for y, a, b, c in paths(x, A, B):
        for left, right in W[y % 128]:
            yield (F(200*c + 2**b * left, 200 * 3**a),
                   F(200*c + 2**b * right, 200 * 3**a),
                   F(133 * 2**b, 200 * 3**a))

def loops():
    for k in range(16):
        assert any(b == k and y == -1 and 1000 * 2**b >= 26 * 3**a
                   for y, a, b, c in paths(-1, k, k))
    ranges = []
    for lo, hi, rho in intervals(-1, 9, 9):
        # C = 1 - R for a signed loop.
        low = max(1-hi, rho, F(1,8))
        high = min(1-lo, F(1,2))
        for j in (1, 2):
            ranges.append((3**j * low, 3**j * high))
    assert any(l <= 1 and h >= 3 for l,h in merge(ranges))
    print('PASS for all signed loops')

# Handoff check. Inward rounding for intervals of usable offsets, outward
# rounding for uncertain scale factors. The C++ sweep uses the same S.
S = 10**9
CUT = [F(k,1000) for k in [151,230,320,480,670,1000,1001]]

def up(v):
    return -((-v.numerator) // v.denominator)

def offset_tables(x, k):
    # x is known only modulo 2^k. Leave at least seven bits for W.
    options = list(intervals(x, 11, min(k-7,10)))
    for threshold in CUT:
        union = merge((l,h) for l,h,r in options if r <= threshold)
        yield [(up(l*S), int(h*S)) for l,h in union if (h-l)*S > 10]

def suffix_gains(m, N=16):
    """Achievable signed gains with at most w halvings, from -m.
    Only magnitudes are stored. Keeping the cheapest U count at an
    equal magnitude and fixed halving count is sufficient.
    """
    states = {m:0}
    best = F(1)
    for w in range(N+1):
        nxt = {}
        for z, a in states.items():
            best = max(best, F(2**w,3**a))
            while 3**a <= 2**(N+1):
                if z % 2 == 0:
                    nxt[z//2] = min(a, nxt.get(z//2,999))
                z = 3*z - 1
                a += 1
        yield best
        states = nxt

def parameters():
    for m in range(1,64,2):
        if m % 3 == 0:
            continue
        gains = list(suffix_gains(m))
        for b in range(20):
            gain = gains[min(19-b,16)]
            bound = CUT[0] if m == 1 else CUT[-1] / gain
            for a in range(1,b+6):
                z = F(2**b,3**a)
                if z*m <= 8 and 2*z >= max(CUT[0],bound):
                    yield int(z*S), up(z*S), m, up(bound*S)

def check_all():
    params = list(parameters())
    with subprocess.Popen(['./check'], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as p:
        print(len(params), len(CUT), file=p.stdin)
        for param in params:
            print(*param, file=p.stdin)
        print(*(up(t*S) for t in CUT), file=p.stdin)
        residues = list(range(3,128,4))
        for k in range(7,18):
            unresolved = []
            for x in residues:
                print(13, file=p.stdin)  # maximum bisection depth for t
                for row in offset_tables(x,k):
                    print(len(row), *(v for pair in row for v in pair), file=p.stdin)
                p.stdin.flush()
                reply = p.stdout.readline().split()
                assert reply and reply[0] in ('0','1')
                if reply[0] == '0':
                    unresolved.extend([x, x + 2**k])
            print(k, 'bits, tested',len(residues),'split',len(unresolved)//2,flush=True)
            residues = unresolved
            if not residues:
                break
        p.stdin.close()
        assert p.wait() == 0
        assert not residues
    print('PASS for all handoffs')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    solve('hits')
    loops()
    check_all()
