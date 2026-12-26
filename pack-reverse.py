"""Write inverse witnesses, to be validated independently by Lean.

A depth-first ternary tree over units. Each line contains the depth,
then either a path integer (sentinel, then U=1 D=0 in inverse order)
or a denominator exponent and a numerator. No pruning criterion here
is used as a mathematical premise.
"""


def visit(y, k, words):
    m = 3**k
    if k >= 12:
        s = (3**(k-12)).bit_length() - 1
        p = (y << s) % m
        if 1 << s <= 2*p <= 5 << s:
            print(k, s, p)
            return
    if k > 60:
        raise ArithmeticError("unexpected depth")
    for u in (y, y+m, y+2*m):
        pending = {}
        for (b, c), code in words.items():
            for j in range(b, m.bit_length()+8):
                p = 1 << j
                a = (c << (j-b)) + m//3
                if (p*u-a) % (3*m) not in (m, 2*m):
                    continue
                w = (code << (j-b+1)) + 1
                if 5*a <= 12*(m-p):
                    print(k+1, w)
                    break
                if a <= 256*m and 128*p >= m:
                    pending[j, a] = w
            else:
                continue
            break
        else:
            if not pending:
                raise ArithmeticError("uncovered residue")
            visit(u, k+1, pending)


if __name__ == "__main__":
    for unit in (1, 2):
        visit(unit, 1, {(0, 0): 1})
