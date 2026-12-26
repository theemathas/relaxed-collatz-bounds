# An auxiliary polynomial with a long gap

This is a **reduction and an open problem**. The counting and derivative
lemmas here are proved. I have no nonvanishing argument in the range
needed to improve the uniform bound. These observations are separate
from the completed [interpolation proof](../recurrence/moment.md).

## Setup

Consider the [sparse path input](halving.md#path-input), clearing fixed
coefficient denominators. Abstractly take integers $x,B,H\ge1$,
$X=\log_2 x$ and terms
$$
 z_i=c_i\,2^{b_i}/3^{a_i}\quad(1\le i\le m),\qquad
 |c_i|\le2^H,\quad |b_i-a_i\log_2 3|\le H .
$$
Here $c_i$ are integers, $a_i,b_i$ are nonnegative integers with
$b_i\le B$, and $x+\sum z_i\equiv0\bmod 2^B$ in the odd-denominator
sense. Terms with $b_i>B$ can be discarded. In applications $H=O(m')$
for a block of $m'$ decreases and $m=O(m')$. The problem is to bound
$B$ relative to $X$ and $m'$.

Write $Z=(Z_1,\ldots,Z_m)$ for formal variables with integer weights
$b_i$. Give $Z^\nu$ weight $w(\nu)=\sum b_i\nu_i$ and put
$S=Z_1+\cdots+Z_m$. Fix an integral gap length $0<W<B$ and a degree
$d\ge1$. We look for an integer homogeneous polynomial $Q$ of degree $d$
and integer $T$ such that

* every term of $Q$ has weight in $[T+W-B,T]$,
* $S Q$ has **no** terms of weight in $(T,T+W)$.

Write $SQ=R+U$, where the terms of $R$ have weight at most $T$ and
those of $U$ have weight at least $T+W$. All three polynomials are
defined before substituting $Z=z$. Define
$$
 P(Y,Z)=YQ(Z)+R(Z)=(Y+S(Z))Q(Z)-U(Z).                        \tag{1}
$$

## Many small solutions

Write $D_j=\binom{m+j-1}j$. There exists $T$ with at least one
eligible monomial for $Q$ and ratio of homogeneous constraints to
eligible monomials at most
$$
 \frac{D_{d+1}(W-1)}{D_d(B-W+1)}
 = \frac{(m+d)(W-1)}{(d+1)(B-W+1)} .                         \tag{2}
$$
Indeed, sum both counts over integral $T$. Each candidate for $Q$
occurs $B-W+1$ times and each forbidden monomial of degree $d+1$
occurs $W-1$ times. This proves the assertion by weighted averaging,
even counting equations with zero left side.

If (2) is at most $1/2$, there exists a nonzero $Q$ with
$\max_\nu |Q_\nu|\le 2m$. In fact with $V$ eligible monomials, try
$(2m+1)^V$ vectors with entries in $[0,2m]$. Each forbidden coefficient
of $SQ$ has at most $2m^2+1$ possible values, so two images coincide.
Subtract. More generally the same bound applies if we choose our own
$T$ with ratio at most $1/2$.

For example, $W\le B/5$ and $d\ge5mW/B$ ensure (2) is at most
$(1/5+1/5)/(4/5)=1/2$. For $W$ a large constant times $X$
and $B/m$ of order $X^{1-\delta}$, a degree of order $X^\delta$
would suffice for the dimension count, provided $B$ is large enough.

## Product formula, including derivatives

Let $\|Q\|_1$ denote the sum of absolute coefficients and put
$$
 h=\log_2\!\left(2^{d+2}(m+1)\|Q\|_1\right).
$$
Assume
$$
                   W > X+h+3(d+1)H.                          \tag{3}
$$
Denote by $Q^{[\nu]}$ the coefficient of $V^\nu$ in $Q(Z+V)$.
Choose any multi-index $\nu$ of **least total order** with
$Q^{[\nu]}(z)\ne0$. Such an index exists for every nonzero $Q$.
Set $k=d-|\nu|$.

**Necessary condition.** At that order,
$$
 x Q^{[\nu]}(z)+R^{[\nu]}(z)=0,\qquad
 2^{W-B-kH}\le |Q^{[\nu]}(z)|
 \le 2^{-X+h+2(k+1)H}.                                      \tag{4}
$$
In particular $B-W\ge X-h-3(d+1)H$. A large gap argument based solely
on dimension counting encounters a serious problem here. The easier
range for (2) has $B-W\gtrsim W>X$, where (4) need not be contradictory.

To prove (4), substitute $x,z$ after taking the coefficient of $V^\nu$
in (1) with $Z+V$. All terms in which a derivative falls on $S$ vanish
by the minimal order condition. On the right, divisibility by
$2^{T+W-w(\nu)}$ follows from the weights in $U$, and from those in
$Q$ together with the given congruence. On the left, the denominator
divides a power of 3 of size at most $2^{T-w(\nu)+(k+1)H}$, since
the exponent of 3 in each monomial denominator is bounded by the
sum of its weights plus the indicated tolerance, in binary log units.
Here $T\ge w(\nu)$ by the support of $Q$. A nonzero value therefore
has absolute value at least $2^{W-(k+1)H}$. On the other hand the
sum of absolute coefficients after taking either derivative, added
over the two polynomials, is at most $2^h$ by the binomial theorem.
As $|z_i|\le2^{2H}$, the absolute value is at most
$2^{X+h+2(k+1)H}$. This proves the vanishing by (3), hence the
upper bound in (4) using $R^{[\nu]}$ alone. The lower bound follows
from the same argument applied to the weight interval of $Q^{[\nu]}$
without $x$.

Thus **every** small solution $Q$ has an exponentially small first
nonzero Taylor coefficient at the arithmetic point. A useful criterion
would give a single small solution with some first nonzero coefficient
of magnitude $\ge2^{-o(X)}$, uniformly in the putative long blocks.
For example a constant-length signed sum of comparable terms need
not be large just because the original sparse sum has positive terms.
Replacing the unknown point by generic indeterminates in this last
step does not suffice.

## A concrete obstruction to the simplest construction

Order $0\le b_1\le\cdots\le b_m\le B$. Suppose one can find $d$
pairs $l_j<r_j$ (repetitions allowed) with $z_{l_j}\ne z_{r_j}$.
Then $Q=\prod_j(Z_{l_j}-Z_{r_j})$ would have a good real lower
bound if the differences were large. But the weight width of $Q$ is
$\sum_j(b_{r_j}-b_{l_j})$, and **if $m>2d$ and every interval of
length $W$ inside $[0,B]$ contains more than $2d$ indices in its
interior**, the product can never meet the second condition.
For any monomial $Z^\nu$ of $Q$ with nonzero coefficient, use
$(T-w(\nu),T+W-w(\nu))\subseteq[0,B]$. One index $i$ inside it
does not occur in any factor. The coefficient of $Z_i Z^\nu$ in
$SQ$ is the same nonzero coefficient, a contradiction.

More generally, every monomial in the support must be accompanied by
others obtained by trading one index. Explicitly for each $\mu$ of
degree $d+1$ in the forbidden strip,
$$
 \sum_{i:\mu_i>0} Q_{\mu-\mathbf e_i}=0,                      \tag{5}
$$
with coefficients outside the allowed support equal to zero. One
can try to use $d+1$ separate groups of indices around widely spaced
anchor weights, requiring a monomial of $Q$ to use one variable from
each group but one. If every possible completion in the forbidden
strip fills the missing group, (5) then asks for signed functions on
tuples with one slot absent, summing to zero on the full tuples
in a strip. The completion condition must be verified even near the
ends of each group. An interior solution with only one nonzero
coefficient missing the first group would be interesting when this
group has exponentially smaller $|z_i|$ than all others and the
variation *within* groups is tightly controlled.

## Related attempts

* In a determinant of partial sums $x+\sum_{b_i<t}z_i$, evaluated at
  $t=s_j+u_k$, the real matrix is a rank-one constant plus errors.
  A nonzero determinant gains a factor $2^K$ per row if all $t$ are
  at distance at least $K$ from both adjacent jumps. Finding many
  good individual choices by averaging is easy. Finding a full grid
  of size $\gg X/K$ with a nonzero determinant is a much stronger
  condition. A matching of entries near jumps can spoil the valuation
  estimate. Expanding such a determinant after subtracting the first
  row from every other row explains the linear dependence on $x$
  in (1).
* Differentiating to reach a coefficient of $Q$ of known size runs
  into terms $Q^{[\nu-\mathbf e_i]}(z)$ from differentiating $S$.
  They are guaranteed to vanish only up to the first nonzero order.
  An alternative is to change a single partial sum, adding to one
  variable while subtracting from its neighbor. This keeps $S$ fixed
  but loses up to one adjacent gap in the difference between valuation
  and denominator budgets. Around degree
  $mX/B$ these losses can already add up to $X$.
