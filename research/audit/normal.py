"""Compute one branch of normal.md. All digits are listed low end first."""

import argparse
from fractions import Fraction


def passes(p, value, b, r):
    """Test all prefixes of b starts, tolerances b/r for lengths 1..r."""
    digits = []
    for _ in range(b + r - 1):
        value, digit = divmod(value, p)
        digits.append(digit)
    for length in range(1, r + 1):
        mod = p**length
        bound = b * mod
        counts = {}
        pattern = 0
        for digit in digits[:length - 1]:
            pattern = pattern * p + digit
        for i in range(b):
            pattern = (pattern * p + digits[i + length - 1]) % mod
            n = counts.get(pattern, 0)
            # Lower discrepancy is worst immediately before a hit.
            if (i - n * mod) * r > bound:
                return False
            counts[pattern] = n + 1
            # Upper discrepancy is worst immediately after a hit.
            if ((n + 1) * mod - i - 1) * r > bound:
                return False
        minimum = 0 if len(counts) < mod else min(counts.values())
        if (b - minimum * mod) * r > bound:
            return False
    return True


def choose(p, sign, a, m, b, j):
    power = p ** b
    for r in range(j, 0, -1):
        period = p ** (b + r - 1)
        inverse = pow(m, -1, period)
        first = None
        u = 1
        while u ** (100 + r) <= power:
            if passes(p, ((a + sign * u) * inverse) % period, b, r):
                if first is not None:
                    return r, first
                first = u
            u += 1
    return 0, 1


def residue(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def blocks(p, prefix=""):
    if p not in (2, 3) or any(c not in "012"[:p] for c in prefix):
        raise ValueError("invalid prime or digits")
    if p == 3 and prefix.startswith("0"):
        raise ValueError("ternary input must be a unit")
    q, omega, sign = 6 // p, int(p == 3), -1 if p == 2 else 1
    n = int(prefix[::-1] or "0", p)
    d = Fraction(sign * n % (p ** len(prefix)) or p ** len(prefix))
    j = 0
    while (1 << j) <= len(prefix) or p ** (1 << j) < (p * d.numerator) ** 1000:
        j += 1
    b = 1 << j
    m = 1
    yield 0, b, None, None, residue(sign * d, p ** b)
    while True:
        power = p ** b
        target = p ** (b - omega) * d.denominator
        while m * d.numerator < target:
            m *= q
        assert m % d.denominator == 0
        assert (m // q) * d.numerator < target
        s = residue(sign * d, power)
        a = m * (sign * d - s) / power
        assert a.denominator == 1
        r, u = choose(p, sign, a.numerator, m, b, j)
        d += Fraction(power * u, m)
        z = residue(sign * d, power * power)
        assert z % power == s
        yield b, b, r, u, z // power
        b *= 2
        j += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, choices=[2, 3])
    parser.add_argument("length", type=int)
    parser.add_argument("--prefix", default="")
    parser.add_argument("--digits", action="store_true")
    args = parser.parse_args()
    if args.length < 1:
        parser.error("length must be positive")
    for start, width, r, u, block in blocks(args.p, args.prefix):
        if args.digits:
            for _ in range(min(width, args.length - start)):
                block, digit = divmod(block, args.p)
                print(digit, end="")
        else:
            print(start, width, r, u)
        if start + width >= args.length:
            break
    if args.digits:
        print()


if __name__ == "__main__":
    main()
