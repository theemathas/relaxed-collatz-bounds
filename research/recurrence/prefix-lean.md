# Recovering the exception threshold from random lifts

The [formal endpoint](../../Bounds/OrdinaryTest.lean) is an equivalence
with ordinary Collatz, not a proof of ordinary Collatz. The content
of the equivalence is a quantitative separation of two regimes of
*relaxed* path length.

## One finite comparison

Fix a positive $d$. Use $2^{M-1}\le y<2^M$, for positive integer $M$.
For $x=d+2^M y$ ask for a path to 1 with at least $M$ halvings and at
most $E$ exceptions **through the $M$th halving**. After that point
allow any relaxed steps. Write $T(d,E,M,y)$ for its least length.
Compute the following Boolean by bounded search, without any real
constants.

* For every $0\le t\le100M$, if $T(1,0,M,y)\le t$, require
  $T(d,E,M,y)\le t+\lfloor M/100\rfloor$.
* Vote yes iff all these implications hold. The ballot passes iff
  strictly more than half the $y$ vote yes.

See [PrefixCheck](../../Bounds/PrefixCheck.lean) and
[PrefixCompare](../../Bounds/PrefixCompare.lean) for the actual
recursive code and its specification. There is no unbounded search
even when the reference test times out.

[PrefixBallot](../../Bounds/PrefixBallot.lean) proves that there
exists $c_d>0$ such that, for every sufficiently large $M$, all but
at most $2^M e^{-c_d\sqrt M}$ values of $y$ give the correct answer
**simultaneously for every $E$**. Correct means yes iff $d$ admits
a path all the way to 1 with at most $E$ exceptions in total.
Consequently the majority result is eventually correct. In
particular the ordinary Collatz conjecture is equivalent to the
ballot at $E=0$ passing for arbitrarily large $M$ for every fixed
positive $d$. The proof gives no stopping rule. Neither a failed
nor a successful ballot at one scale certifies the answer.

## Quantitative separation

Let $c_*$ be the [unrestricted speed](../speed/lean.md), put
$\lambda=\ln 2/r$, and put
$$
 A(r)=1+\lambda+c_* (\ln 2+\lambda\ln 3).
$$
When $d$ can reach 1 within budget, $T/M$ tends to $A(\ln4)$
in probability. Otherwise it lies above any fixed constant below
$A(\ln(7/2))$ with probability tending to 1. The latter coefficient
exceeds the former by more than $1/50$. All fixed positive margins
give error $O(\exp(-c\sqrt M))$ for some $c>0$.

* In the first case, take a fixed path from $d$ and continue around
  $1,4,2,1$ until exactly $M$ halvings. The up count $a$ is
  $M/2+O(1)$. The lifted endpoint is $z+3^a y$ with $z=1$ or $2$.
  [PrefixUpper](../../Bounds/PrefixUpper.lean) gives a sharp typical
  upper bound for completing such progressions, and
  [PrefixFinish](../../Bounds/PrefixFinish.lean) combines the costs.
* Before $M$ halvings the lift has the same parity decisions as the
  path on $d$. A prefix of $a$ ups and $b\le M$ downs must have
  $b\ln 2\le\ln d+ar$. Indeed every up multiplies the unlifted
  value by at most 4, and by at most $7/2$ when the budget forbids
  reaching 1. One may drop trailing ups at $b=M$ before projecting.
  Thus the affine slope stays above
  $S=\exp((\lambda\ln 3-\ln 2)M)/d$ throughout the constrained part.
  At its first crossing of $S/2$ the slope is still at least $S/4$,
  and the prefix cost is already at least $(1+\lambda)M-O_d(1)$.
  See [PrefixRecord](../../Bounds/PrefixRecord.lean).
* Apply the [speed proof](../speed/lean.md) to the remaining
  logarithmic height $\ge M(\ln 2+\lambda\ln 3)-O_d(1)$.
  Crucially, one cannot condition on the chosen prefix and assume
  fresh low bits. [PrefixTest](../../Bounds/PrefixTest.lean)
  bounds the exceptional mass at **all** relevant subsequent
  records, using the small affine offset at a record and the
  [two-base separation](../bounds/roth.md) on the fixed progression.
  [PrefixWindow](../../Bounds/PrefixWindow.lean) absorbs the
  polynomial losses and [PrefixLower](../../Bounds/PrefixLower.lean)
  proves the lower deviation statement.
* The majority assertion only needs the reference and at most two
  more comparisons. The relaxed theorem gives a least feasible cap
  $m$. Votes are monotone in $E$. Success at $m$ and failure at
  $m-1$ (if $m>0$) therefore give every answer at once.

The quantitative steps use the same native dependencies as the
speed theorems. The equivalence of deterministic iteration and
zero-exception feasibility itself needs no such computation.
