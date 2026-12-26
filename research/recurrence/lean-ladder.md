# The Lean sparse arithmetic proof

The principal arithmetic result is [Bounds.ladderMoment](../../Bounds/LadderMoment.lean).
For natural parameters with
$$
s\ge 10^6,\quad m\ge 2^{4s(\lfloor\log_2 s\rfloor+1)},\quad
m^{100}\le L\le 2^{s^2},\quad J\le m^2,\quad K\le 2^{\lfloor L/s\rfloor},
$$
take $2^L\le x\le 2^{L+1}$ satisfying [SparseEq](../../Bounds/Block.lean).
That is, write $r(i,j)=2^j/3^i$ and suppose
$$
  Dx+\sum_{u<J}c_u r(i_u,j_u) = D r(a,b)y
$$
with $x,y,a,b,i_u,j_u,D$ natural, $1\le D\le K$, integer
$|c_u|\le K$, $i_u,j_u\le K(L+1)$, and $1/K\le r(i_u,j_u)\le K$.
Then
$$
             s b\le 100000(m+J+1)L.
$$
Only the stated arithmetic conditions are needed. No legality
or ordering of the represented paths is assumed.

The simpler [Bounds.ladder](../../Bounds/Ladder.lean) proves the same
conclusion when $m\ge 2^{4s^2}$, $m\le L$, $J\le 2^{\lfloor L/s\rfloor}$,
with no upper cutoff on $L$. Both were checked by Lean 4.28.0.
The stronger proof uses a different construction from the historical
[moment note](moment.md), and the formal statement only covers sample
sets with a controlled number of runs, as needed here.

## 1. Sampling

Put $R=\lfloor L/s\rfloor$ and $G=10000R$.
[Step](../../Bounds/LadderStep.lean) obtains a normalized ratio $r>1$
equal to $2^v/3^t$ or its reciprocal, with
$$
  v s, h s\le m,\quad
  h\ge s(\lfloor\log_2 s\rfloor+1),\quad
  2^h(r-1)\le 1\le 2^{h+2}(r-1)/r.
$$
It pigeonholes normalized powers using the orbit and noncoincidence
lemmas of [the upstream project](https://github.com/Leeham06972452/relaxed-collatz-conjecture/tree/c647b37ea852839c70535d32f80eba1755bf1cbe/lean).
Set $n=32\lfloor L/h\rfloor$. If $b$ violates the claimed bound,
[Sample](../../Bounds/LadderSample.lean) gives $U\subset[0,n)$,
$|U|\ge n/2$, consisting of at most $J+1$ runs of consecutive integers,
with $2^{\lfloor L/2\rfloor}\le T\le 2^{2L}$ and
$$
   |T r^i - 2^G z_i|\le 2^{100R}\qquad (i\in U,\ z_i\in\mathbb Z).
$$
Indeed, choose an offset $b_0$ so that at least half the samples
$b_0+vi$ avoid all the forbidden intervals $|b_0+vi-j_u|<G$.
Choose $q$ with $1\le 3^q/2^{b_0}\le3$.
Multiplying the equation by $3^{q+ti}/2^{b_0+vi}$, the left part
through the earlier terms has only a power of two in its denominator.
The right part from the later terms has only a power of three in
its denominator and is divisible in its numerator by $2^G$.
Coprimality gives an exact integer multiple of $2^G$.
The real contribution from the earlier terms is small.
Reverse the sampling indices if needed for $r>1$.
[SampleRuns](../../Bounds/LadderSampleRuns.lean) charges each interior
run endpoint to a distinct forbidden interval.

## 2. Integer coefficients with many vanishing moments

Put $d=|U|$, $e=\lfloor n/s\rfloor$, $m_0=d-e$, $H=s^{12}$
and $Q=\lfloor n/H\rfloor+1$. Write $M$ for the number of runs,
$n_{q,a}$ for the count of nodes of residue $a$ modulo $q$, and
$$
  E_{q,i}=\max(0,n_{q,i\bmod q}-1-\lfloor d/q\rfloor),\qquad
  A_i=\prod_{q=1}^Q q^{E_{q,i}} .
$$
The [excess estimate](../../Bounds/LadderExcess.lean) is
$$
    s^3\sum_{q=1}^Q\sum_{i\in U} E_{q,i}\le n^2
    \qquad\text{if }s\ge22,\quad (M+1)^2s^{24}\le n\le2^{s^2}.
$$
For $q<(M+1)H$ the discrepancy is bounded by $M$ directly.
For $a=(M+1)H$, $b'=Q+1$, the [sieve](../../Bounds/LadderSieve.lean)
gives
$$
 \sum_{a\le q<b'}\sum_{u\bmod q}(n_{q,u}-d/q)^2
 \le b'd+2b'd\sum_{j=1}^n\frac1j+2\lfloor n/a\rfloor d M.
$$
To see this, expand the squares and count pairs $x<y$ with $y-x=kq$.
Interchange the divisors $q,k$. At fixed $k,x$ there are at most
$|U\cap[x+ka,x+kb')|/k+M$ choices, by disjoint blocks of length $k$.
When one sums back, a pair at distance $t$ incurs weight
$\sum_{t/b'<k\le t/a}1/k\le \sum_{a\le q<b'}1/q+b'/t$
by [subdivision of intervals](../../Bounds/LadderHarmonic.lean).
The first term cancels against the squared mean.
A [Young inequality](../../Bounds/LadderVariance.lean) converts this
variance bound into the aggregate estimate.

Now $\prod_i A_i < 2^{4ne}$ by the upper bound on $n$.
Use a simultaneous [pigeonhole argument](../../Bounds/LadderInterpolate.lean)
on $e$ coefficients of $F(X)$ in the binomial basis, each in
$[0,2^{4n})$, and subtract two lists equal modulo $A_i$ at each $i$.
Then $F\ne0$, $\deg F<e$, $A_i\mid F(i)$, $|F(i)|\le2^{6n}$.
For
$$
   D_i=\prod_{j\in U\setminus\{i\}}(i-j),\qquad
   D_* = d!\,\frac{(HQ)!}{(Q!)^H},
$$
one has $|D_i|\mid D_* A_i$ by [prime valuations](../../Bounds/LadderFactor.lean).
The prime powers up through $Q$ are covered by $d! A_i$.
The larger ones are covered by the multinomial.
Define $p_i=D_*F(i)/D_i$. The [height bounds](../../Bounds/LadderHeight.lean)
and [Lagrange interpolation](../../Bounds/LadderMomentGrid.lean) give
$$
    |p_i|\le 2^{36n(\lfloor\log_2 s\rfloor+1)},\qquad
    \sum_{i\in U}p_i\binom ij=0\quad(0\le j<m_0).
$$
In the interpolation identity the degree of $F(X)\binom Xj$ is
strictly below $d-1$. At least one integer $p_i$ is nonzero.

## 3. Propagation of small moments

This part also proves the simpler theorem using a direct pigeonhole
choice of $p_i$. There is no need for confluent determinants here.
Write $A_j'=\sum_i p_i\binom ij$,
$B_j=\sum_i p_iTr^i\binom ij$ and $\gamma=(r-1)/r$.
The [shift identity](../../Bounds/LadderShift.lean) is
$$
   \gamma^j B_j=\sum_{i<n} T(r-1)^i A_i'\binom ij.
$$
The initial vanishing gives $|B_j|\le1$ for $0\le j\le e$.
A [sign argument](../../Bounds/LadderSigns.lean) via the Horner
recursion for shifting a polynomial by 1 shows that a product of
at most $e$ distinct factors $2t-1-2i$, $0\le t<n$, makes
all $A_i'$ nonnegative after multiplication.
Each factor times $\binom ij$ is a combination of $\binom ij$
and $\binom i{j+1}$ with coefficients of size at most $4n$.
A factorial lower bound for the absolute product of the factors
then gives the [sliding estimate](../../Bounds/LadderWeights.lean).
It bounds $|B_k|$ by
$2^{7n+(h+2)(e+1)}$ times the maximum on the preceding $e+1$
moments.

Every $B_k$ is close to a multiple of $2^G$ by the integral
coefficients $p_i\binom ik$. Even after the sliding loss the bound
is strictly below half that modulus. Rounding the multiple to zero
resets the error bound at each step.
[The contradiction](../../Bounds/LadderPolynomial.lean) comes from the
largest index with $p_i\ne0$, where $|B_i|\ge T$.

## Reproduction and scope

Run `lake build Bounds.Ladder Bounds.LadderMoment` after the usual
[project setup](../../LEAN.md). On an import of both modules,
`#print axioms Bounds.ladder` and `#print axioms Bounds.ladderMoment`
give only `propext`, `Classical.choice` and `Quot.sound`. There is no
native evaluation or unfinished proof in either arithmetic theorem.
The conversion to path bounds separately uses the project's path
construction and its certificate dependencies. This argument does
not establish a fixed power saving or a uniform logarithmic path bound.
