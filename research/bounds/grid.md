# A linear bound when the large exponents lie near an arithmetic grid

This is a separate partial result on the arithmetic bottleneck.
It needs no conjecture about Collatz or recent Diophantine announcements.
It gives a fixed power saving for a class of valuation patterns, **not**
for unrestricted paths. The argument combines a short linear recurrence
for integer errors with a classical bound for two 2-adic logarithms.

## 1. A small-digit obstruction

Let $p=3^t$, $q=2^v$, with $t,v$ positive integers and
$1/3\le p/q\le 3$. Let $x$ be a positive integer with
$X=\log_2 x$ large and $v\le2X$. Put $D=\lceil X/v\rceil+1$.
Suppose $h\ge1$ and
$$
                  D(h+\ln(2X))\ln^2(2X)=o(v).                 \tag{1}
$$
Here and below the little-oh assumptions concern arbitrary sequences
with $X\to\infty$.

**Theorem.** If $m\ge 2D+1$, the congruence
$$
                x+\sum_{j=0}^{m-1} c_j(q/p)^j
                                \equiv0\bmod q^m               \tag{2}
$$
with integers $|c_j|\le2^h$ is impossible for all sufficiently large
$X$. For example one may take $v\ge X^{1/2+\delta}$ and
$h\le X^\delta$ for any fixed $\delta>0$ in this range.

The 2-adic input we use is, for nonzero odd integers $A,B$ of absolute
value at most $2^H$, $H\ge1$, and integer $k\ge1$,
$$
 v_2(A3^k-B)\ll H\ln^2(k+2) \qquad(A3^k\ne B).                 \tag{3}
$$
For multiplicatively independent $3,B/A$, apply
[Bugeaud–Laurent, Théorème 3](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4)
as stated in [Bugeaud's survey, Theorem H](https://www.birs.ca/workshops/2012/12ss131/files/bugeaud_LFL.pdf#page=6)
to the rational bases $3,A/B$ with exponents $k,1$, fixed prime 2,
and logarithmic height parameters $O(1),O(H)$ respectively.
If $B/A=\pm3^i$ with $i$ integral then $|i|=O(H)$ and (3) follows
by factoring differences of squares, using
$v_2(3^j-1)\le2+v_2(j)$ and $v_2(3^j+1)\le2$ for $j>0$.
These exhaust dependence by prime factorization.

The same proof in fact gives $O(H\ln^2(2+k/H))$ in (3). In
the cited bound take the logarithmic height parameters comparable
to 1 and $H$, so $b'=O(1+k/H)$. In the dependent case
$O(\ln(2+k+H))$ also suffices. Thus the factor $\ln^2(2X)$ in
(1) and (7) below can be weakened to $\ln^2(2+X/v)$. Indeed
if $H_0\ln^2(2+X/v)=o(v)$ then $H_0=o(v)$, whence
$H_0\ln^2(2+X/H_0)=o(v)$ by splitting off
$H_0\ln^2(v/H_0)=o(v)$.

**Proof of the theorem.** Let
$$
 H_0=100D(h+\log_2(2X)),\qquad d=\lfloor(X+H_0)/v\rfloor .
$$
Then $H_0\ln^2(2X)=o(v)$ and $d\le D$. Define integers
$$
        W_j=\frac1p(p/q)^j
           \left(x+\sum_{i<j}c_i(q/p)^i\right),\qquad 1\le j\le m.
$$
Indeed the parenthesis vanishes modulo $q^j$ by (2) and has
denominator dividing $p^{j-1}$. In particular
$$
        q W_1=x+c_0,\qquad q W_{j+1}=p W_j+c_j.                \tag{4}
$$
If $d=0$, $0<x+c_0<q$ for large $X$, impossible. Hence assume
$d\ge1$. Only $j\le2d+1$ will be used. On that range
$$
   W_j=\frac{x}{q}(p/q)^{j-1}+O(2^h3^j/q),\qquad
                         |W_j|\le 2^{X-v+H_0/10}.               \tag{5}
$$

Take integer coefficients $a_0,\ldots,a_d$, not all zero, with
$$
              \sum_{i=0}^d a_i c_{j+i}=0\qquad (1\le j\le d),
             \qquad |a_i|\le d!\,2^{hd}\le 2^{H_0/10}.
$$
Use a maximal nonsingular minor and one further column, or a unit
vector at rank zero. Thus $V_j=\sum_{i=0}^d a_i W_{j+i}$ satisfies
$qV_{j+1}=pV_j$ for $1\le j\le d$. Since $p,q$ are coprime and the
$V_j$ are integers, $q^d\mid V_1$. But
$$
                  |V_1|\le2^{X-v+H_0/2}<q^d
$$
by (5) and the choice of $d$. Hence $V_1=0$.

Let $P(Z)=\sum_{i=0}^d a_i Z^i$ have degree $l\le d$.
Using (5) in the vanishing relation gives
$$
                 |P(p/q)|\le 2^{-X+H_0/2}.
$$
The exponent bounds follow directly by summing at most $d+1$
terms, each involving the minor bound and at most $2d+1$ factors
of 3. Since $H_0=o(X)$ we have $l\ge1$. The integer
$$
             N=q^l P(p/q),\quad |N|\le2^{2H_0},\quad
                         N\equiv a_l3^{tl}\pmod{2^v}           \tag{6}
$$
is nonzero since $0<|a_l|<2^v$. Also $a_l3^{tl}\ne N$ by the
size bound, since $t\log_2 3\ge v-\log_2 3$ and $l\ge1$.
Their 2-adic valuations coincide below $v$ and are at most $H_0$.
Remove this common power and use (3) with $k=tl=O(X)$.
It gives $v\ll H_0\ln^2(2X)$, a contradiction.

The choice of degree is important. The same $d$ has to make the
initial relation vanish by divisibility and leave only a small
numerator in (6). Using an arbitrarily large multiple of $X/v$
in the recurrence does not do both.

## 2. Implication for sparse expansions

Take the sparse congruence from
[Section 4 of the interpolation proof](../recurrence/ladder.md#4-a-sparse-arithmetic-bound),
but allow any positive integer $M$ with $M\le X$. Thus
$$
 x+\sum_{i=1}^s c_i 2^{b_i}/3^{a_i}\equiv0\bmod 2^B,\qquad
 s\le M,\quad |c_i|\le2^M,\quad |b_i-\alpha a_i|\le M,
                  \quad \alpha=\log_2 3,
$$
with nonnegative integer exponents. Suppose for some positive
integer $v\le X$ and $w\ge0$ that
$$
  \operatorname{dist}(b_i,v\mathbb Z)\le w
       \quad\text{for every }b_i\le 10X,\qquad
 (1+X/v)(M+w+X/v+\ln X)\ln^2(2X)=o(v).                        \tag{7}
$$
**Conclusion.** Then $B\le 10X$ for large $X$.

In fact if $B>10X$, discard terms with $b_i>10X$, retaining
precision $\lfloor10X\rfloor$. Round $b_i$ to $jv$ for a
nonnegative integer $j$, and take $t$ nearest to $v/\alpha$.
We have $j=O(1+X/v)$ and $|a_i-jt|=O(M+w+1+X/v)$.
Factor out $(2^v/3^t)^j$. The remaining coefficient can be
made integral by multiplying everything by a common
$2^u3^u$ with $u=O(M+w+1+X/v)$, using the exponent bounds.
Group equal $j$. New coefficients have binary log size
$O(M+w+X/v+\ln X)$, so the first theorem applies with the new
$X'=X+O(M+w+1+X/v)=X+o(v)$.
Take $m=\lfloor10X/v\rfloor$, deleting all terms with $j\ge m$,
and using zeros for empty positions. This is (2), with
$m\ge 2(\lceil X'/v\rceil+1)+1$ since $X/v\ge1$ for large $X$.
This proves the conclusion.

For example suppose a block of $\lceil L^{1/3}\rceil$ decreases
in the original construction starts at bit length comparable to
$L$ and has all the relevant halving exponents, as measured from
the block start, within $L^{1/3}$ of multiples of a single
$v\in[L^{2/3+\epsilon},X]$, where $\epsilon>0$ is fixed.
Then $M=O(L^{1/3})$ is valid for the expansion after clearing
fixed denominators, and **the whole block costs $O(L)$**.
This would yield $O(L^{5/3})$ if such a modulus existed in every
full block, grouping separately in dyadic ranges of the bit length
and charging each incomplete block $O(L^{4/3})$ in its range.
There is no argument for (7) in general. The result instead rules
out a class of attempts to construct very long paths forced by
almost equally spaced valuation jumps, even allowing missing grid
points, clusters and arbitrary bounded-size digits.

In particular the condition is automatic, up to absolute factors
in $w$, for the [bounded-digit recurrence](../recurrence/envelope.md)
on a block where the jump lengths $k_i$ are positive multiples
of $v$ plus $O(1)$, since cumulative errors are $O(L^{1/3})$.
Use the recurrence itself to obtain the congruence, with
$b_i,a_i$ the partial sums of $k_i,p_i$ and coefficients $u_i$.
The deviation bound follows by summation of (10) there, and
the terminal scaled integer is divisible as required after
multiplication by the total ratio. Here $X$ refers to the
bit logarithm of the recurrence state at block start.
