# Two-base separation at all large scales

This supersedes the scale restriction in the [fixed-degree proof](ridout.md).
The application to hard inputs is in [Intervals](../../Bounds/Intervals.lean).
The main result here, [Bounds.Roth.gap](../../Bounds/RothIndex.lean), says
that for positive integers $r,s$ and a natural number $C$, at **every**
sufficiently large integer scale $M$,
$$
 r^a s^b < e^M X |X-Y|
$$
for distinct positive integers $X,Y$ with $\ln \max(X,Y)\le CM$,
$r^a\mid X$ and $s^b\mid Y$. The bases need not be coprime.
The threshold is ineffective. We use the classical method of
[Roth (1955)](https://doi.org/10.1112/S0025579300000644).
This result is a special case of classical Diophantine approximation.
We make no novelty claim for the inequality. We prove every part
needed for this application in Lean, with no imported Diophantine
approximation theorem and no native evaluation.

## The index lemma

Write $|d|=\sum_i d_i$. For each $n$ and $\eta>0$ there is $K$ with
the following property. Take a nonzero integral polynomial in $n$
variables of partial degrees at most $d_i\ge1$. Suppose $H\ge1+|d|$,
every coefficient has absolute value at most $e^H$ and $d_i\ge Kd_j$
for $i<j$. If $x_i$ are nonzero rationals with reduced denominators
$q_i$ satisfying
$$
                      d_i\ln q_i\ge KH ,
$$
then some normalized derivative of orders $h_i\le\eta d_i$ is
nonzero at $x$. The normalized derivative means the coefficient
of $Z^h$ in $P(x_1(1+Z_1),\ldots,x_n(1+Z_n))$.
This is the theorem `Bounds.Roth.strong`. The hypothesis
involves denominator heights only. Here is the proof.


Induct from the empty box to $n+1$ variables. Put
$\varepsilon=\min(1,\eta/2)$, $\delta=\varepsilon^2/(8(n+1))$
and take $K$ larger than $5K(n,\delta),5/\delta,1/\varepsilon$.

1. Split off the last variable of degree bound $D$. The coefficient
   matrix with rows indexed by monomials in the other variables
   and columns by powers of the last has rank $1\le r\le D+1$.
   Take the determinant $W$ of the $r$ by $r$ array of mixed normalized
   derivatives. The last orders index columns $0,\ldots,r-1$.
   One can choose the first-block row orders with all entries below
   $r$ so that $W$ is nonzero. Also $W$ separates as a polynomial in
   the first block times one in the last. Indeed, factor the coefficient
   matrix at rank $r$. Each derivative array then factors through
   dimension $r$. For nonvanishing use echelon bases with distinct
   leading monomials, ordering by an injective linear weight on the box.
   At these $r$ exponents one can interpolate all functions by
   polynomials of individual degrees below $r$ (multiply linear
   factors excluding each other point). Thus the binomial evaluation
   vectors span, and the corresponding leading term determinant
   is nonzero. In one variable the full set of $r$ orders works.
   See [LadderRoth](../../Bounds/LadderRoth.lean) and its imports.
2. $W$ has partial degrees bounded by $r d_i$ and coefficient
   absolute values bounded by $\exp(5rH)$ from the determinant
   expansion and binomial sums. Use a nonzero coefficient to select
   two intersecting integral slices. Their product is $W$ times
   that coefficient, so we need no height estimates on rational
   factors. See [LadderRothHeight](../../Bounds/LadderRothHeight.lean),
   [RothRead](../../Bounds/RothRead.lean) and
   [RothSlice](../../Bounds/RothSlice.lean).
3. Apply induction to the first slice with height parameter $5rH$
   and precision $\delta$. For the last, multiplicity $k$ at a
   rational with reduced denominator $q$ forces some nonzero
   coefficient of absolute value at least $q^k$. Hence
   $k\le\delta rD$. Combining gives a nonzero normalized
   derivative of $W$ with orders at most $\delta r d_i$.
4. Expand by permutations and distribute each derivative among
   the columns using Vandermonde convolution. In a nonzero summand,
   among the at least $\varepsilon r/2$ columns of index at most
   $\varepsilon r/2$ there is one whose share of **each** order is
   at most $\varepsilon d_i/2$. Otherwise the sum over columns and
   coordinates of shares divided by $d_i$ would exceed
   $\varepsilon^2 r/4>(n+1)\delta r$. The initial row orders
   are at most $D\le\varepsilon d_i$ on the first block. The column
   order is at most $\varepsilon D$ (also when $r=1$).
   A product of two binomial weights is a linear combination of
   weights up to the sum of their orders. This gives the required
   derivative of the original polynomial. See
   [RothRecover](../../Bounds/RothRecover.lean) and
   [RothIndex](../../Bounds/RothIndex.lean).

## Removing the restriction on scales

Follow the [fixed-degree argument](ridout.md), but suppose there are
arbitrarily large bad scales. Choose $n$ such $M_i$ with successive
ratios at least the index constant, and set
$N=\prod M_i,\ d_i=N/M_i,\ L=(2C+1)N$. A violation at $M_i$
forces the reduced denominator of $Y_i/X_i$ to have logarithm at
least $M_i-1$ (cancel the common divisor in the divisibility
inequalities). Therefore $d_i\ln q_i$ dominates
$1+\sum d_i$ by an arbitrarily large factor as the smallest
$M_i$ grows.

Use binomial derivatives throughout so the coefficient and Taylor
expansion costs have logarithm $O(1+\sum d_i)$ even as degrees vary.
[The auxiliary estimate](../../Bounds/RothAuxiliary.lean) with
$\varepsilon=1/(16(2C+1))$, $n>10/\varepsilon^2$ now gives
$$
 nN=\sum d_i M_i\le 100(1+\sum d_i)+8L\varepsilon n
    =100(1+\sum d_i)+nN/2,
$$
impossible. See [RothGap](../../Bounds/RothGap.lean). This is
ineffective because we extract a finite tuple from an assumed
unbounded set of bad scales without bounding its first element.
