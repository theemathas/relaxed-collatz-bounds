# Slow lifts of all-ones binary suffixes

[Bounds.ProgressionLimit](../../Bounds/ProgressionLimit.lean) proves
a weighted extension of the worst-case lower bound in
[progressions.md](../recurrence/progressions.md). The subsequence of
scales needed below comes from the formal [two-base gap argument](../bounds/ridout.md).
The proof does not assume a subspace theorem. The last section below gives a stronger result
for **every** sufficiently large dyadic scale using [Roth.gap](../bounds/roth.md).

Write $s(r)$ for the typical coefficient of physical length plus
$r\ge0$ times the exception count, and
$\Delta=1/\ln 2+1/\ln 3$. In particular $s(0)=c_*$.
For any $0<\theta<1$ and $0<C<s(r)+\theta\Delta$
there is $d>0$ such that for arbitrarily large integers $M$,
$$
 B=\left\lceil\frac{\theta M}{1-\theta}\right\rceil,\qquad
 n=2^B(y+1)-1,\qquad 0\le y<2^M
$$
give at most $2^M\exp(-dM)$ values of $y$ allowing a trace to $1$
of weighted length less than $C\ln n$.
These are distinct inputs, and the top half of the lifts alone give
$\gg2^M$ examples in the dyadic interval $[2^{B+M-1},2^{B+M})$.
The Lean declarations are `Progression.weighted_many` and `Progression.tau_many`.

Taking $\theta$ arbitrarily close to one gives arbitrarily large $n$
for which every trace costs more than $C\ln n$ for any fixed
$C<s(r)+\Delta$. In particular
$$
 \limsup_{n\to\infty}\frac{\tau(n)}{\ln n}
 \ge c_*+\Delta > 6.7779.
$$
The Lean declarations `weighted_worst`, `tau_worst` and `tau_worst_explicit`
are stated in the equivalent frequently-at-infinity form. The
numerical inequality uses the [certified canonical lower bound](canonical-lean.md).
The residue estimate has only the three standard Lean axioms.
The integrated speed bounds inherit compiler trust through earlier
verified finite checks.

## Counting residues with one grid argument

For fixed counts $a,b=B+t$ and a horizon $h\le M/20$, assume
$2^t\le 3^a 2^{M-h}$. Then on the separated scales the mass of
any one residue modulo $2^h$ of $\lfloor 3^a n/2^b\rfloor$ is at
most $20\cdot 2^{M-h}$. Separation is needed up to the larger of
$a,t+h$, defined precisely in
[ProgressionBasic](../../Bounds/ProgressionBasic.lean).

Put $A=3^a,D=2^t,m=2^h,N=2^M$.
[ProgressionApprox](../../Bounds/ProgressionApprox.lean) produces
coprime $p,q$ with
$$
 m\le q\le N,\qquad q|qA-pDm|\le Dm.
$$
For $A\le D$ use $p=1,q=\lfloor Dm/A\rfloor$.
For $Dm\le N$ use $p=A,q=Dm$. Otherwise pigeonhole
$iA\bmod Dm$, $0\le i\le H=2^{\lfloor M/4\rfloor}$, in $H$ equal cells.
Reduce the resulting fraction, leaving $q\le H$ and
$H|qA-pDm|\le Dm$. The inequality $A>D$ and $H\ge m$ rule out $p=0$.
Separation now forces $q>2^{\lfloor M/10\rfloor}$.

Consider any block of $q$ consecutive $y$. For any pair giving the
chosen residue and separated by $z\ge0$, subtracting the floors gives
$|Az-Dmk|\le D$ for some natural number $k$. Thus
$$
 |pz-qk|\le 1+q/m\le 2q/m.
$$
Measure each gap from the first success in the block.
With $d=\lfloor 2q/m\rfloor$, the residues $(d+pz)\bmod q$ are
distinct and at most $2d$. There are at most $5q/m$ successes.
Completing the last block gives the asserted bound.
See [ProgressionGrid](../../Bounds/ProgressionGrid.lean) and
[ProgressionResidue](../../Bounds/ProgressionResidue.lean).

## The forced prefix and the residual path

For any path from $x$ to $z$ using $a$ ups and $b$ halvings, the
strict upper bound $x<2^b s$ with integral $s$ implies $z<3^a s$.
This follows by induction on the trace. When $x=n$ and $b\le B$,
take $s=2^{B-b}(y+1)$. The linear lower bound gives
$3^a s-3^a/2^b\le z\le3^a s-1$, so $3^a\ge2^b$.
In particular the first passage to slope at most $1/2$ occurs after
$B$ halvings. Cutting at exactly $B$ proves its prefix costs at
least $B+B\ln2/\ln3=\Delta B\ln 2$. Its final state is at least $n/4$
since the crossing overshoots by at most a factor of two.
See [ProgressionForced](../../Bounds/ProgressionForced.lean).

Choose $D<s(r)$ sufficiently close that $C<D+\theta\Delta$.
The [priced lower argument](../../Bounds/LadderPriceLowerCut.lean)
gives cost at least $D(\ln n-(h+3)\ln 2)$ on the residual path unless
there is an abnormally cheap continuation test at a subsequent record,
including the first passage itself. Here $h=\lfloor M/L\rfloor$ for
a sufficiently large fixed integer $L$. The strict coefficient margin
absorbs this loss since
$\theta(B+M)\le B$, $\ln n\le(B+M)\ln2$ and the prefix has already
cost $\Delta B\ln2$.

Only paths of at most $T=KM$ operations are relevant, for some fixed
integer $K$. The continuation test depends only on the low $h$ bits
and fails on at most an $\exp(-\Omega(h))$ fraction of residues.
Every relevant record has state
$\lfloor 3^a n/2^{B+t}\rfloor+j$ for some $0\le j\le a$.
A test is needed only at states at least $2\cdot2^h$ so, eventually,
$T\le2^h$ gives $2^t\le3^a 2^{M-h}$. The residue bound and a union
bound over $a,t,j$ now cost only $O((T+1)^3)$ in the exceptional
fraction. This proves the theorem on the scales separated through
$(K+1)M$. See [ProgressionTest](../../Bounds/ProgressionTest.lean),
[ProgressionRare](../../Bounds/ProgressionRare.lean),
[ProgressionProfile](../../Bounds/ProgressionProfile.lean) and
[ProgressionMany](../../Bounds/ProgressionMany.lean).

## Uniformity in the allowance

[PriceNet](../../Bounds/PriceNet.lean) proves that for every
$\delta>0$ there is a finite set of prices such that every $s\ge0$
can be rounded down to a test price $r$ while losing at most $\delta$
in speed. Use an 8-Lipschitz bound on a compact interval and the
finite limit for large prices. Rounding down never increases the
exception premium. Consequently the event that **some trace** violates
the lower bound for the curve at its own realized exception rate is
covered by finitely many priced lower deviations. Take the largest
required separation constant and use a union bound before selecting
scales. In particular for every $\varepsilon>0$ infinitely many inputs
$x$ satisfy simultaneously for all traces to 1 with $e$ exceptions
$$
   \frac{a+b}{\ln x}\ge
   \mathrm{curve}(e/\ln x)+\Delta-\varepsilon .
$$
See [ProgressionUniform](../../Bounds/ProgressionUniform.lean),
`Progression.frontier`. Monotonicity and the limit at zero give, for
any sublinear allowance $E(x)=o(\ln x)$, infinitely many $x$ with
every qualifying trace longer than $12.781\ln x$.
[ProgressionCaps](../../Bounds/ProgressionCaps.lean) checks this
numerical consequence and the version for every smaller constant than
$3/\ln(4/3)+\Delta$. These are necessary conditions, including when
no trace satisfies the allowance.

## Every sufficiently long interval

The stronger gap theorem now supplies separation at **all** sufficiently
large scales. [Intervals](../../Bounds/Intervals.lean), theorem
`Bounds.Progression.intervals`, proves the following. For
$0<\delta<1$ and $\delta\Delta<\varepsilon$ there exists $\sigma>0$
such that for every sufficiently large $N$ and every integer
$N^{1-\sigma}\le H\le N$, at least $N^\delta$ integers in $[N,N+H)$
satisfy the displayed simultaneous inequality. For the proof, choose
$\max(0,1-\varepsilon/\Delta)<\theta<1-\delta$, then $\sigma$
small enough that the interval still contains more than $N^\delta$
lifts after subtracting the exceptional set for the entire ambient
range. See [the interval count](../../Bounds/EntropyProgressionInterval.lean).
The quantitative threshold is ineffective.
