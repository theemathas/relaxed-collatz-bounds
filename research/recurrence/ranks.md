# A rank criterion allowing holes in geometric samples

This is a **conditional route** to a power saving. The theorem below
extends the [near-ratio argument](../bounds/near-ratio.md) to samples
with holes if certain local ranks agree. I have no proof of that
agreement for general paths. The test isolates a failure that any
counterexample to this route must exhibit. The arithmetic input is
[the proof of (4) there](../bounds/near-ratio.md#separation-at-the-rational-power-ratio)
including its use of Matveev's theorem.

## 1. Statement

Write $r=p/q$ where $(p,q)=(3^t,2^v)$ or $(2^t,3^v)$ for positive
integers $t,v$, and $1/3\le r\le3$. Take
$$
  Y\to\infty,\quad 1\le\Delta\le\min(Y,\log_2 q),\quad
  D=Y/\Delta,\qquad F=\ln(2+Y+\log_2 q).
$$
For positive integer $N$ assume
$$
      N=o(\Delta),\qquad D^6 F^3=o(Y),\qquad D^5 F^2=o(N).       \tag{1}
$$
Let $U\subseteq\{0,\ldots,N\}$ have size at least
$3(N+1)/4$, and suppose $T$ is real with $2^{Y/2}\le T\le2^{2Y}$.
Suppose for each $i\in U$ there is an integer $W_i$ with
$$
                        |W_i-T r^i|\le 2^{-\Delta}.             \tag{2}
$$

For $V\subseteq U$, define $S(V)$ to be the rational vector space
of lists $x\in\mathbb Q^V$ satisfying
$$
        \sum_{i\in V}\lambda_i x_i=0
$$
for every integral relation $\sum_{i\in V}\lambda_i W_i=0$
with $|\lambda_i|\le 2^{\Delta/4}$.
Thus $S(V)$ is computable by a finite, potentially expensive rank
test. Write $d=\dim S(U)$. Let $g$ be the greatest distance
between consecutive elements of $U$.

**Theorem.** For large $Y$ at least one of the following happens,
with $V_k=U\cap(U-k)$ for $1\le k\le g$.

* Some $S(V_k)$ has dimension **larger** than $d$.
* Some restriction of $S(U)$ to $V_k$ or $V_k+k$ has rank
  **less** than $d$.
* Some restriction of $S(U)$ to
  $V_k\cap V_{k+1}$, $1\le k<g$, has rank **less** than $d$.

All comparisons are in dimension $O(D)$, as proved below. The first
alternative is possible in principle because a rational combination
of short relations whose coefficients cancel on the deleted
coordinates need not be spanned by short relations avoiding those
coordinates. The other alternatives say that a nonzero vector of
$S(U)$ can vanish on a large overlap. When $U$ has density $1-o(1)$
every overlap tested still has size $(1-o(1))N$.

## 2. An invertible matrix through the holes

Every $W_i$ is positive and at most $2^{3Y}$, by (1)–(2).
For any $V$, the dimension of $S(V)$ is at most $\lceil 20D\rceil$
for large $Y$. Otherwise take $l=\lceil20D\rceil$ independent
coordinate functionals on $S(V)$ and try nonnegative integer
coefficients through $\lfloor2^{\Delta/4}\rfloor$ at these positions.
The number of choices is at least $2^{5Y}$, but the number of possible
integer sums against $W$ is at most $1+l\,2^{3Y+\Delta/4}$.
A collision would give a forbidden dependence. In particular
$1\le d\le\lceil20D\rceil$, using that $W$ belongs to $S(U)$.

The essential invariance is that whenever $V$ and $V+k$ are both
subsets of $U$, the short relations on them are identical under
translation. Indeed if $\sum\lambda_i W_i=0$ on $V$ then
$$
     \left|\sum\lambda_i W_{i+k}\right|
        \le (N+1) 2^{-3\Delta/4}(1+3^N)<1
$$
by (2) and $N=o(\Delta)$. This integer is zero, and the converse
uses the negative shift.

Suppose none of the alternatives holds. Use as rows a basis
matrix for $S(U)$ and denote its columns by $s_i\in\mathbb Q^d$.
The restrictions of $S(U)$ to $V_k,V_k+k$ lie in
$S(V_k),S(V_k+k)$ respectively. Their ranks are $d$ while both
latter dimensions are at most $d$ by the first alternative's
failure and the translation rule. Hence these two restrictions
are identical under translation, and for some invertible
$d\times d$ matrix $A_k$ over $\mathbb Q$ we have
$$
                   s_{i+k}=A_k s_i\qquad(i\in V_k).
$$
If $i\in V_k\cap V_{k+1}$ then $A_{k+1}s_i=A_1 A_k s_i$.
By the third alternative's failure these columns span the space.
Thus $A_k=A_1^k$ for every $k\le g$. Joining successive elements of
$U$ now gives
$$
             s_i=A^{i-i_0}s_{i_0},\qquad A=A_1,\quad i_0=\min U.   \tag{3}
$$
This is the required recurrence extension, obtained even though
there need not be $d$ consecutive observed positions.

## 3. Height and sparse support

The vector $s_{i_0}$ is cyclic for $A$ because the columns span.
In particular the primitive integer polynomial $Q$ generating
over $\mathbb Q$ the ideal
$$
                \{P:P(A)s_{i_0}=0\}
$$
has degree exactly $d$, and $Q(A)=0$.
Indeed the first dependence of successive powers of $A$ on this
vector gives a forward invariant span and (3) makes it the whole
space. The resulting polynomial annihilates all these powers.

As in the dimension proof but now using all $|U|$ coordinates,
there is a nonzero integer relation against $W$ of height
$\max|\lambda_i|\le 2^{\lceil10Y/N\rceil}$, by pigeonholing
nonnegative coefficients up to this bound. The exponent is below
$\Delta/4$ by (1). Hence $\sum\lambda_i s_i=0$ and
$Q$ divides $\sum\lambda_i Z^{i-i_0}$ in $\mathbb Z[Z]$ by
primitivity. Thus with logarithmic Mahler measure as in
[the near-ratio proof](../bounds/near-ratio.md),
$$
     \mathfrak m(Q)\ll Y/N+\ln(N+1),\qquad
     \ln\|Q\|_1\le d\ln2+\mathfrak m(Q).
$$

Since $N/d\to\infty$ and $|U|\ge3(N+1)/4$, some interval
$[l,l+4d]$ inside the sampling range contains at least $d+1$
observations. This follows by partitioning into consecutive blocks
of $4d+1$ positions and discarding the last incomplete block.
Choose a nonzero integer polynomial $H$ of degree at most $3d$
so that $P=QH$ is supported only on the possible exponents
$i-l$ from the observed positions in this interval.
There are at most $3d$ homogeneous equations in $3d+1$ coefficients.
Using a maximal nonsingular minor and one further column gives a
choice of height at most $(3d)!\|Q\|_1^{3d}$, also valid at rank
zero. Consequently
$$
    \mathfrak m(P)\le\ln\|P\|_1
           \ll D^2+D(Y/N+\ln(N+1)).
$$
By (1) this is $o(\Delta)$, and
$D^4 F^2(1+\mathfrak m(P))=o(Y)$. In particular $P(r)\ne0$
since divisibility by $qZ-p$ would force Mahler measure at
least $\ln q$.

Write $P=\sum P_jZ^j$. Equation (3) and $Q(A)=0$ give
$\sum P_j s_{l+j}=0$ over its support. Since $W$ belongs to the
row space, $\sum P_j W_{l+j}=0$ as well. Hence by (2)
$$
                 0<|P(r)|\le
             \|P\|_1\,2^{-\Delta}/(T r^l)
                      \le 2^{-Y/2+o(Y)} .
$$
But applying the [near-ratio separation estimate (4)](../bounds/near-ratio.md#separation-at-the-rational-power-ratio)
to the irreducible factors of $P$, with total degree at most $4d$,
gives $-\ln|P(r)|\ll D^4 F^2(1+\mathfrak m(P))=o(Y)$.
This contradiction proves the theorem.

## 4. What this gives for paths

In [the sparse arithmetic problem (5)](ladder.md#4-a-sparse-arithmetic-bound)
use $X=\log_2 x$, $X^{1/3}\le M\le X^{2/3}$ and at most $M$
terms. Fix $0<\eta<1/15$ and put
$$
          G=\lceil X^{1-\eta}\rceil,\quad
          v=G,\quad t=\lfloor v/\alpha+1/2\rfloor,\quad
          N=\lfloor X^{1/3}\rfloor,\qquad \alpha=\log_2 3 .
$$
If $B/(M G)\to\infty$, there is a sampling interval
$b=b_0+vi$, $0\le i\le N$ in $[0,B-G]$ such that a set
$U$ of $(1-o(1))N$ of its indices satisfies
$|b-b_j|>2G$ for every term exponent $b_j$. Indeed
$vN=O(MG)$, and the exceptional $b$ have total number $O(MG)$,
so average over the integer $b_0$.

Use $r=3^t/2^v\in[1/3,3]$, $q_0=\lceil b_0/\alpha\rceil$
and, for $i\in U$, take
$$
        W_i=\frac{3^{q_0+ti}}{2^{b+G}}
               \left(x+\sum_{b_j<b} c_j 2^{b_j}/3^{a_j}\right),
       \qquad T=\frac{x3^{q_0}}{2^{b_0+G}} .
$$
These are integers $W_i$ since later terms vanish modulo $2^{b+G}$
and all earlier denominators are cleared. Indeed
$|\alpha(q_0+ti)-b|=O(1+N)=o(G)$ and $M=o(G)$. Also
$$
                 |W_i-T r^i|\le 2^{-G+O(M+N)}.
$$
This gives (1)–(2) with $Y=X$, $\Delta=G/2$. Thus a long block
as above must exhibit one of the rank defects, even on every such
dense sample. Conversely excluding all three defects on a suitable
sample would yield $B=O(M X^{1-\eta})$ and therefore
$\tau(n)=O((\log n)^{2-\eta})$ by
[the usual block argument](ladder.md#5-application-to-total-path-length).

One failed shortcut is to choose a basis of $d$ observed indices
once and ask that it survive all translations. Even a loss
fraction tending to zero can be much larger than $1/d$.
Another is to oversample at much smaller $v$ while keeping the
normalization $2^G$. Within each uninterrupted sample run the
$W_i$ then satisfy $2^v W_{i+1}=3^t W_i$ exactly by integrality
and the small error. This gives easy rank comparisons on such
runs, but a shift across a hole can cost $G$ bits in coefficients.
The short-relation bound is a small fraction of $G$.
A promising question is whether nested restrictions and changes
of the coefficient threshold can force a common low-dimensional
space through holes, without paying for every missing basis vector.
The present criterion only applies once the stated rank tests hold.
