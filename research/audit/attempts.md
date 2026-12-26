# Two incomplete ideas for a power saving

These are notes on the sparse congruence (5) of
[the ladder argument](../recurrence/ladder.md#4-a-sparse-arithmetic-bound).
Neither idea establishes a stronger bound.

## A short multiplier when there are no holes

At consecutive progression indices $j$ the real numbers
$T_0 r^j$ with $r=3^t/2^v$ are close to multiples of $2^K$
at all good positions. We would like a polynomial with integer
coefficients supported on the good positions, small $\ell^1$
norm and a high order zero at 1. The norm controls the sum of
the approximation errors. The zero should allow the weighted
sum to have size strictly between the error and the divisibility
threshold.

With full support an elementary choice is
$$
 P(z)=\prod_{i=1}^s(1-z^i)^{(s+1-i)h}
$$
for integers $s,h>0$. It has order $m=h s(s+1)/2$ at 1 and
degree $D=h s(s+1)(s+2)/6$, with
$$
                 \ln\|P\|_1=O(h s\ln(2s)+\ln(D+1)).
$$
Indeed take $\rho=s/(s+1)$ and $z=e^{iu}$.
On the circle $|1-z^i|\le\rho^{-1/2}|1-\rho z^i|$.
Inserting the absolutely convergent logarithm series gives
$$
 \ln |P(z)|\le -\tfrac m2\ln\rho
   -h\sum_{n\ge1}\frac{\rho^n}{n}
                   \sum_{i=1}^s(s+1-i)\cos(inu).
$$
The inner sum is at least $-(s+1)/2$ by expanding
$|\sum_{j=0}^s e^{ijnu}|^2$. This gives the bound on the
circle and hence on every coefficient by Fourier integration.

Increasing $s$ to a small power of $X$ would allow a power
saving on log height relative to $m\asymp X/\ln X$.
The problem is that the actual support must avoid holes
clustered around the exponents in the sparse sum.
Multiplying $P$ by another polynomial $Q$ to enforce vanishing
of selected coefficients typically leaves too little control
over $Q(r)$.

## A local correction instead of deleting coefficients

Write $\lambda=1/r$ and $F=PQ$. The following formal trick
treats one isolated endpoint $J$. A weighted sum of real
progression values through $J$, after factoring out its last
geometric term, has multiplier
$$
          \sum_{j=0}^J F_{J-j}\lambda^j,\qquad F_i=[z^i]F.
$$
Viewed modulo $2^K$ this depends on only the last
$l=\lceil K/v\rceil$ positions, since $\lambda$ has 2-adic
valuation $v$. Assume $J\ge l-1$. Any desired change to the
residue has an expansion $\sum_{j<l}d_j\lambda^j$ with
$0\le d_j<2^v$, obtained by repeatedly taking the residue
modulo $2^v$, subtracting it and dividing by $\lambda$.
We may accomplish it by adding
$$
             \sum_{i=j}^{l-1}d_i [z^{i-j}]P^{-1}
$$
to $Q_{J-j}$ for $0\le j<l$. This is triangular inversion
using $P(0)=1$ and gives exactly the desired coefficient
changes $d_j$ in $F$. The added coefficients are nonnegative,
and at most $2^v\binom{m+l}{l}$ by coefficientwise majorization
of $P^{-1}$ by $(1-z)^{-m}$.

But the same correction also changes later coefficients over
a range of length $D$. Endpoints closer than $l$ interfere,
and even processing well-separated endpoints in increasing
order gives no correction at an endpoint in the final $D$
positions beyond the permitted degree of $Q$. Log height of
the correction also becomes problematic when $l$ is large.
This is a local identity only. Applying it to the congruence
would additionally require tracking the powers of two and
three factored out at *each* boundary. A multiplier congruence
cannot be used without accounting for those valuations.
