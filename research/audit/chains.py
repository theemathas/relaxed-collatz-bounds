"""Checks C and D using a common denominator, with no rounding.
Stdout is a transient certificate for D. Status goes to stderr.
"""
import sys
from bisect import bisect_right
from functools import lru_cache
from local import W, prefixes

def offset_options(x, ups, downs, Q):
    """Reach y by a prefix, then use the criterion there.
    Returns minimum R, left and right offsets scaled by Q, and a witness.
    """
    for y,p,q in prefixes(x, ups, downs):
        P = 3**p
        assert Q % (200*P) == 0
        step = (Q // (200*P)) * 2**q
        c = 2**q*y - P*x
        bias = 200*c*(Q // (200*P))
        for l,r in W[y % 128]:
            yield 133*step, bias + l*step, bias + r*step, (p,q,c,l,r)

def check_loops():
    for k in range(16):
        assert any(y == -1 and q == k and 26*3**p <= 1000*2**k
                   for y,p,q in prefixes(-1,k,k))
    # When k >= 16 and the total U count is floor(k/log_2(3))+j,
    # s = u/3^j. Every prefix here leaves enough of both counts.
    Q = 200*3**9
    intervals = []
    for rho,L,H,_ in offset_options(-1,9,9,Q):
        for j in (1,2):
            low = max(Q-H, rho, Q//8)
            high = min(Q-L, Q//2)
            intervals.append((3**j*low,3**j*high))
    end = Q
    for l,r in sorted(intervals):
        if l <= end:
            end = max(end, r)
    assert end >= 3*Q
    print('C pass',file=sys.stderr)

# Q is divisible by all denominators used for scales, offsets and bounds.
T = 2**16
Q = 1000*2**16*3**24

def choices():
    """Return m, slope z=2^b/3^a scaled by Q/T, sufficient lower bound
    on R for a successful signed suffix scaled by Q, and witnesses."""
    for m in range(1,64,2):
        if m % 3 == 0:
            continue
        need = [(1001*Q//1000,(0,0,0,m))]*20
        for y,p,q in prefixes(-m,10,16):
            # 2^q/3^p is achieved after q halvings. To lift we need b+q <= 19.
            cand = (1001*Q // (1000*2**q))*3**p
            need[q] = min(need[q], (cand,(p,q,3**p*m+2**q*y,-y)))
        for q in range(1,20):
            need[q] = min(need[q], need[q-1])
        for a in range(1,25):
            for b in range(20):
                z = (Q // (T*3**a))*2**b
                if z*m*T > 8*Q or 2*T*z < 151*Q//1000:
                    continue
                req,suffix = need[19-b]
                if m == 1 or 2*T*z >= req:
                    yield m,z,req,(a,b,m),suffix

@lru_cache(maxsize=4096)
def rectangles(t,u):
    # t,u are scaled by T. r,R are scaled by Q.
    strips = []
    for m,z,req,main,suffix in PARAMS:
        r, R = t*z, u*z
        if r < 151*Q//1000 or m*R > 8*Q:
            continue
        if r >= req:
            cap = 8*Q
        elif m == 1:
            cap = 5*Q//2
        else:
            continue
        strips.append((r, m*R, m*r, cap, main, suffix))
    return strips

def cover(x,k):
    """Check D for x mod 2^k. A failure triggers splitting that residue."""
    by_ratio = {}
    for rho,L,H,proof in offset_options(x,11,k-7,Q):
        assert 0 < L < H
        by_ratio.setdefault(rho, []).append((L,H,proof))
    ratios = sorted(by_ratio)
    tables = [([],[],[])]
    active = []
    for rho in ratios:
        active.extend(by_ratio[rho])
        left,right,proofs = [],[],[]
        for L,H,proof in sorted(active):
            if not right or H > right[-1]:
                left.append(L)
                right.append(H)
                proofs.append(proof)
        tables.append((left,right,proofs))

    slabs = []
    def slab(t,u):
        # x,y bound coverage at t/T and u/T. The same affine strip must
        # extend both endpoint intervals. Its lower and upper edges are
        # affine in the phase, so this works throughout the slab.
        moves = []
        for r,high,low,cap,main,suffix in rectangles(t,u):
            left,right,proofs = tables[bisect_right(ratios,r)]
            if left and left[0]+high < cap:
                moves.append((left,right,high,low,cap,main,suffix,proofs))
        answers = []
        x,y = Q,Q
        while min(x,y)<8*Q:
            best = x+y
            for left,right,high,low,cap,main,suffix,proofs in moves:
                if x+y >= 2*cap:
                    continue
                val = min(x-low,y-high,cap-high)
                if left[0]>val or 2*right[-1]+low+high<=best:
                    continue
                i = bisect_right(left,val)-1
                X,Y = min(right[i]+low,cap), min(right[i]+high,cap)
                if X >= x and Y >= y and X+Y > best:
                    best = X+Y
                    ans = main + proofs[i] + suffix
                    bx,by = X,Y
            if best == x+y:
                mid = (t+u)//2
                return t < mid and slab(t,mid) and slab(mid,u)
            answers.append(ans)
            x,y = bx,by
        slabs.append((u,answers))
        return True

    if slab(T,2*T):
        print(k,len(slabs))
        for u,answers in slabs:
            print(u,len(answers))
            for ans in answers:
                print(*ans)
        return True
    return False

def check_rectangles():
    def visit(x,k):
        if k > 17:
            raise AssertionError((x,k))
        if k >= 7 and cover(x,k):
            return 1,k
        a,b = visit(x,k+1)
        c,d = visit(x+2**k,k+1)
        return a+c, max(b,d)
    count,k = visit(3,2)
    print('D pass:',count,'residues, max depth',k,file=sys.stderr)

if __name__ == '__main__':
    check_loops()
    PARAMS = tuple(choices())
    check_rectangles()
