"""Small exact arithmetic for sharp.md. Run separately from sharp.cpp."""
from fractions import Fraction

n = 17895
upper = Fraction(n)
for a in range(1, 39):
    upper *= 3 + Fraction(1, a+1)
    if a == 37:
        assert 2**74 <= upper < 2**75
assert upper < 4**38

assert 2**71 < n * 3**36
assert 2**72 < n * 3**37
assert n * 7**74 < 8**74
assert n**3 < Fraction(4, 3)**110

word = (
    "UDUDUDDUDUDUDDDUDDUDUDUDDUDUDDUDUDDUDUDDDUDDUDDDDUDDDUD"
    "UDDUDUDUUDDDDDUDUDUDUDUDDDDDDUDDDUDDDUDDDUDUDDUDDDUDDDD"
)
x = n
for letter in word:
    if letter == "U":
        x = 3*x + 1
    else:
        assert letter == "D" and x % 2 == 0
        x //= 2
assert (x, word.count("U"), word.count("D")) == (1, 37, 73)
print("Arithmetic and (37,73) witness passed")
