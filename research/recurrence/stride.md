# A full window of separated sums

## Formal statements

Write $\|x\|_{\mathbb Z}=\min_{z\in\mathbb Z}|x-z|$.
Let $D,G,L$ be natural numbers with
$10^{10}\le D,\ D^{20}\le G,\ G\le L\le GD$ and put $N=D^{10}$.
There are natural numbers $v,t$ with
$$
1000G\le v\le2000G,\qquad 1\le r=3^t/2^v\le3
$$
such that for **each** integer $1\le T\le 2^{2L}$,
$$
\max_{0\le i<N}\|Tr^i\|_{\mathbb Z}>2^{-\lfloor G/100\rfloor}.
\tag{1}
$$
Consequently at that same stride there exist $2^L$ integer vectors $a$
with $|a_i|\le2^{\lfloor G/8\rfloor}$ for which the real values
$$
\sum_{i=0}^{N-1} a_i r^i
$$
have pairwise distance at least $2^{-L}$.

The Lean declarations are
[Bounds.Ratio.stride_gap and Bounds.Ratio.stride_spread](../../Bounds/LadderRatioStride.lean)
and [Bounds.spread](../../Bounds/LadderSpread.lean).
The combined theorem weakens the digit bound to $2^G$ for
[entropy compression](../../Bounds/Entropy.lean).
The gap statement uses a complete interval of consecutive indices.
It says nothing by itself about which index witnesses the gap or
whether that index could be among the holes of a partial sample.
Passing to partial samples is a separate step.

## Algebra from an exceptionally accurate full window

The [extraction lemma](../../Bounds/LadderRatioSample.lean) is as follows.
Suppose $1\le r\le3$ is rational, $T$ an integer in the range of (1),
and there are integers $W_i$ satisfying
$$
|Tr^i-W_i|\le2^{-H}\qquad(0\le i<N).
$$
Let $K,d,P,Q,E$ be natural numbers with
$$
2K+2\le N\le L,\quad d\le K,\quad 10L\le\min(Pd,QK),\quad Q\le P,
\quad P+10N+Ed+10\le H.
$$
Then there exists $p\in\mathbb Z[X]$, irreducible over $\mathbb Q$,
of degree in $[1,d]$, whose coefficients have absolute values at most
$2^{2K+Q}$ and for which $|p(r)|<2^{-E}$.

To see this, write $R_j(f)=\sum_i f_i W_{i+j}$ for the shifted
evaluation of a polynomial with coefficients $f_i$.
The samples lie in $[0,2^{4L+1}]$.
Take all polynomials of degree at most $d$ with $d+1$ independent digits
in $[0,2^{P-2})$. Their $R_0$ values are integers between zero and
$2^{P-2+5L+1}$, with strict upper bound.
Since $(P-2)(d+1)>P-2+5L+1$,
[pigeonholing](../../Bounds/LadderRatioSampleDigit.lean) gives a
nonzero difference $A$ with $R_0(A)=0$. A second application with
$(K,Q)$ gives $B$. The aim is to have one polynomial with both
the low degree of $A$ and the low height of $B$.

For either $f=A,B$ we have
$$
2^H |T r^j f(r)-R_j(f)|\le 2^{P+N}\qquad(0\le j\le K).
$$
Using this at $j=0$ and $r^j\le 2^{2N}$ shows that $|R_j(f)|<1$.
Thus both recurrences
[hold exactly](../../Bounds/LadderRatioSampleShift.lean) through shift $K$.

In [Euclidean division](../../Bounds/LadderRatioSampleRead.lean)
over $\mathbb Q[X]$, if two recurrences of degrees $b\ge a$
hold through shift $b$, the remainder recurrence holds through
shift $a$. Indeed the quotient degree is at most $b-a$, and
$R_j(X^i f)=R_{j+i}(f)$.
Consequently a common divisor still satisfies the recurrence at zero.
Clearing denominators and taking primitive part gives an integral
$g\ne0$ [dividing both](../../Bounds/LadderRatioSamplePrimitive.lean)
$A,B$ with $R_0(g)=0$.

Every integral divisor of $B$ has coefficients at most $2^{2K+Q}$
in absolute value. This follows from
[Mahler measure](../../Bounds/RatioFactor.lean) via multiplicativity,
the lower bound 1 for nonzero integral polynomials and the
upper bound by the absolute coefficient sum.
Now $\deg g\le d$ and
$$
2^H T |g(r)|\le2^{2K+Q+N}.
$$
In particular $2^{E\deg g}|g(r)|<1$. Degree-zero factors
have absolute value at least one, so some nonconstant irreducible
factor $p$ has $2^{E}|p(r)|<1$. This proves the lemma.

## Choosing the stride

Use $F=2K+Q$ and assume $(4d+(F+2d))2d<E$.
For consecutive candidate strides $v$, use
$t(v)=1+\lfloor\log_3(2^v)\rfloor$.
The [ratios](../../Bounds/RatioStride.lean) $r_v=3^{t(v)}/2^v$
belong to $[1,3]$, with $r_{v+1}=a r_v/2$, $a\in\{1,3\}$.
Suppose that consecutive ratios both have irreducibles $p,q$
of the kind just found. The polynomials $p(2X),q(aX)$ both take
values of absolute value $<2^{-E}$ at $r_v/2$ and have
height in bits at most $F+2d$.

The [Sylvester determinant](../../Bounds/RatioSeparation.lean)
of these two polynomials has absolute value $<1$. In detail,
replace row zero by the evaluation row at $r_v/2$ multiplied by
$2^E$, scaling the determinant by $2^E$.
Each entry of that row is now bounded by $2^{2d}$, since a column
is a monomial multiple of one of the two polynomials.
With $n\le2d$ rows and entry bound $2^{F+4d}$ the resulting determinant
is at most $2^{(n+F+4d)n}$ in absolute value.
Hence the original integral determinant vanishes. The polynomials
are irreducible over $\mathbb Q$ after the substitutions and must be
proportional.

This [propagates](../../Bounds/RatioChain.lean) over $k$ successive steps.
With $p,q$ now the first and last polynomials we get
$$
p_i 2^{ki} c=q_i A^i\quad\text{for all }i,
$$
where $A$ is odd and $c\in\mathbb Q$ is nonzero.
Both constant coefficients are nonzero, since no multiple of $X$
that is irreducible over $\mathbb Q$ can be this small at $r_v\ge1$.
Eliminating $c$ at $i=0$ and taking $j=\deg p\ge1$ forces
$2^{kj}\mid q_j p_0\ne0$, impossible if $k>2F$.
Thus some candidate avoids all such irreducibles.

In [the parameter choice](../../Bounds/LadderRatioStride.lean)
take $e=\lfloor G/D^{10}\rfloor$ and
$$
N=D^{10},\quad K=D^6,\quad d=D^2,\quad P=100eD^9,\quad
Q=100eD^5,\quad E=1000eD^7,\quad H=\lfloor G/100\rfloor .
$$
The hypotheses imply $D^{10}\le e$ and $eD^{10}\le G\le 2eD^{10}$,
which suffice for the displayed inequalities above and $2F<1000G$.
Use the candidate strides $1000G,\ldots,2000G$.
The stride avoiding irreducibles satisfies (1) by contraposition.

## From the gap to separated values

Put $R=2^L,\ M=R^2,\ h=2L+1,\ B=2^{\lfloor G/100\rfloor}$.
Consider independent uniform digits $u_{ji}\in[0,B)$ for
$0\le j<h,\ 0\le i<N$, and $X=\sum_{j,i}u_{ji}r^i$.
All averages here are finite sums.
For $\|z\|_{\mathbb Z}\ge1/B$ the
[geometric sum](../../Bounds/LadderSpreadPhase.lean)
$S_m(z)=\sum_{j<m}e^{2\pi i jz}$ has magnitude $\le B/2$
because $|e^{2\pi i z}-1|\ge4\|z\|_{\mathbb Z}$.
For any frequency $1\le |b|\le M$, (1) supplies at least one
coordinate with this cancellation in each step.
[Product expansion](../../Bounds/LadderSpreadWalk.lean) yields
$|\mathbb E e^{2\pi i bX}|\le 2^{-h}$.

For any rational $y$, expanding the
[squared kernel](../../Bounds/LadderSpreadKernel.lean) gives
$$
\mathbb E |S_M(X-y)|^2\ge M-M^2 2^{-h}=M/2.
$$
If $\|X-y\|_{\mathbb Z}\ge1/R$ for every choice of digits, the
same geometric sum estimate would bound this average by $M/4$.
So some choice achieves distance $<1/R$.

Take one such choice for each $y=j/(R/4)$, $0\le j<R/4$.
[Add $0,1,2,3$](../../Bounds/LadderSpread.lean) to its constant
coefficient. The resulting $R$ sums, multiplied by $R$, are within
1 of distinct multiples of 4. For different $j$ use residues modulo
$R$, and for fixed $j$ use the distinct translates. This proves
the spacing, with coefficient bound
$h B+4\le2^{\lfloor G/8\rfloor}$.

## Strengthening to a linear window

[Bounds.Ratio.short_gap and short_spread](../../Bounds/LadderRatioShort.lean)
give the same conclusions for
$
N=30000000D,\qquad
G\ge 10^{16}D(1+\lfloor\log_2 D\rfloor),
$
retaining $10^{10}\le D$ and $G\le L\le GD$.
This dependence on $D$ in the window length is optimal up to constants
when $L$ is comparable to $GD$. Indeed $N$ digits of magnitude at most
$2^G$ allow at most $2^{(G+2)N}$ choices, and at least $2^L$ are required.
There are three changes to the argument.

1. **Unequal degrees and heights.**
   For integral $p,q$ with degrees $m,n\le d$, coefficient bounds
   $2^h,2^k$, and evaluated at $|x|\le4$, use the
   [product of column sums](../../Bounds/LadderRatioWeightedDet.lean)
   to bound the absolute determinant. If both absolute values are
   $<2^{-(2d+E)}$, rescaling the evaluation row by $2^E$
   makes its entries at most 1 in absolute value. The Sylvester
   columns then have absolute sums at most $2^{k+n+1}$ and
   $2^{h+m+1}$ respectively. Thus noncoprimality follows when
   $E>(k+n+1)m+(h+m+1)n$. Take global caps $F\ge d$ on height
   in bits and degree respectively. Require of each candidate
   irreducible of degree $m>0$, height in bits $h\le F$ only that
   $|p(r)|<2^{-20(Fm+dh)}$. For consecutive candidates the
   dilations raise the heights by at most $2m$ and $2n$.
   Both accuracy exponents exceed
   $2d+(k+3n+1)m+(h+3m+1)n$ by at least one, since each
   cross term is controlled by the cost of either polynomial.
   Hence [the stride argument](../../Bounds/LadderRatioWeighted.lean)
   still applies.

2. **Weighted factor extraction.** Let $\mathcal M(g)$ be Mahler
   measure. The [score](../../Bounds/LadderRatioWeightedFactor.lean)
   $
     2^{20(F+2d)\deg g}\mathcal M(g)^{20d}|g(r)|
   $
   is multiplicative on nonzero integral polynomials, and at least
   one on nonzero constants. If this score is less than one, an
   irreducible factor $p$ of positive degree $m$ also scores less
   than one. Its height in bits can be taken to be
   $h=m+\lceil\log_2\mathcal M(p)\rceil$. The score dominates
   $2^{20(Fm+dh)}|p(r)|$, including the rounding cost.
   So the new exclusion test applies whenever
   $\deg g\le d,\ \mathcal M(g)\le2^{F-d}$.

3. **Budget adapted to the multiplier.**
   Put $e=\lfloor G/10^8\rfloor$, $d=5000D$, $F=500e$,
   $K=10000000D$, $P=250000e$ and $U=\lfloor\log_2D\rfloor+26$.
   For each $T$ take
   $
     a=\lfloor\log_2 T\rfloor,\quad A=\max(N,\min(L,a+1)),\quad
     R=1+\lfloor 10A/P\rfloor,\quad Q=1+\lfloor 10A/K\rfloor .
   $
   Since $T\le2^{2A}$ the two pigeonhole arguments work with scale
   $A$ and budgets $(R,P)$ and $(K,Q)$. For their common divisor
   $g$ we have $\deg g\le R\le d$ and
   $\mathcal M(g)\le (K+1)2^Q\le2^{U+Q}\le2^{F-d}$.
   The estimate on $2^HT|g(r)|$ above, now using $T\ge 2^a$,
   gives [score less than one](../../Bounds/LadderRatioWeightedSample.lean)
   because
   $
      20(F+2d)R+20d(U+Q)+2K+Q+N<H+a .
   $
   The constants are intentionally generous. For example $Q\le120e$
   and $20(5000D)U\le e$. Using $PR\le10A+P$ and $QK\le10A+K$
   leaves slack in both the $H$ and $a$ terms. Only $R,Q$
   and the local scale $A$ adapt to the multiplier. The exclusion
   test, hence the stride, works for all $T$ at once.

## Reproduction

After the [Lean setup](../../LEAN.md), run
`lake build Bounds.LadderRatioShort`.
Import that module and run

```lean
#print axioms Bounds.Ratio.stride_gap
#print axioms Bounds.Ratio.stride_spread
#print axioms Bounds.Ratio.short_gap
#print axioms Bounds.Ratio.short_spread
```

All four give only `propext`, `Classical.choice` and `Quot.sound`.
None requires a Collatz theorem, an admitted lemma, native evaluation
or external computational certificates.
