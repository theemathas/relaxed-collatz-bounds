# Speeds in thin progressions

Use the conventions of [the dyadic speed theorem](lean.md).
Write $A_H(x)$ for the minimum number of ups to make exactly $H$
halvings with arbitrary endpoint. At the representative zero the
count is 0, also realized by $H$ halvings from $2^H$. Put $D=2^B3^G$, $a=A_B(d)$
and $s=(1+\mu)/(\ln 2-\mu\ln 3)$.

**Relaxed optimum.** For every natural $K$ and $\varepsilon>0$ there
exists $c>0$ such that for all large enough $M$, uniformly in
$B+G\le KM$ and $0\le d\le D$, all but at most
$2^M\exp(-c\sqrt M)$ integers $2^{M-1}\le y<2^M$ satisfy
$$
 |\tau(d+D y)-[B+a+s(M\ln 2+(G+a)\ln 3)]|\le\varepsilon M.
$$
See [Horizon.law](../../Bounds/HorizonLaw.lean). Uniformity here
allows the progression to change with the scale. The count is
per progression. Prescribing a word as long as a constant times
the number of free bits can change the principal term.

## Preventing an escape through a bad prefix

Define the slope of a path with $u$ ups and $v$ halvings as
$\sigma(u,v)=3^u/2^v$. There is an absolute $S\ge 1$ such that for
every starting value $x$, every horizon $H$ and **every** legal path
from $x$ with $v\le H$,
$$
 \sigma(A_H(x),H)\le S\sigma(u,v).
$$
This is [Horizon.bound](../../Bounds/Horizon.lean).
It is enough to prove a uniform slope bound at $H$ and append
this construction to any prefix, using its remaining budget $H-v$.

Lift the input by a large multiple of $2^H$ to use the descent
certificates (the optimum depends only on that residue). A successful
strict improvement of the reciprocal slope past 1 with $v\le H$
uses at least one halving, so we can recurse. At a short horizon
use ordinary operations. The point is what to do if the long loop
from a state $y$ shadowing $-1$ would overshoot the target.
[HorizonLoop](../../Bounds/HorizonLoop.lean) realizes a loop for
*any* requested number of halvings through $v_2(y+1)$, with reciprocal
slope bounded below. If more are needed, take the whole loop and one
more halving to restore the half-integer normalization.
[HorizonStep](../../Bounds/HorizonStep.lean) then uses the finite local
rule. Every retry increases the bounded offset in
$x+d'=(y+1)/\sigma$ by at least $1/256$. The finite pieces are absorbed
by the short-horizon allowance. This also supplies the uniform initial
error in [the conditional rate proof](return.md).

## From the barrier to a local speed law

* [Lower bound](../../Bounds/HorizonForce.lean). Every path to 1
  must perform at least $B$ halvings, by positivity and the size of the
  input. Stop it after $B$. Earlier slopes were at least
  $3^a/(2^B S)$. Hence the usual record test can start with a barrier,
  irrespective of how many ups were spent by the actual prefix.
  The excess ups both consume time and raise the slope at the cut.
  [HorizonLower](../../Bounds/HorizonLower.lean) applies the uniform
  exceptional-set bound for record events from the
  [prefix proof](../recurrence/prefix-lean.md).
* [Upper bound](../../Bounds/HorizonUpper.lean). Lift an optimum
  prefix for $d$ to $d+D y$. The endpoint is $z+3^{a+G}y$ where
  $0\le z\le 2\cdot3^{a+G}$ by [HorizonLift](../../Bounds/HorizonLift.lean).
  Normalize the residue into $[1,3^{a+G}]$ by shifting $y$ by
  $-1,0$ or $1$. This reduces to the positive ternary progression
  estimate, costing only a bounded endpoint adjustment to the count.

## Ordinary visits on thin ternary progressions

Fix $C>3/\ln(4/3)$. Count $0\le x<2^M$ such that $w=3^A x+d$
does not visit $[0,2^z]$ in the first $C\ln w$ ordinary operations
(including time zero). The case $w=0$
succeeds immediately at time zero. For $0\le d\le3^A$,

* for every fixed natural $K$ there are $c,D>0$ giving a count
  at most $2^M e^{-cz}$ for all sufficiently large $M$ if $A\le KM$ and $z\ge D\ln M$
  ([Wide.major](../../Bounds/WideMajor.lean)),
* there are $\beta,c,H>0$ giving a count at most $H2^M e^{-cz}$
  for all sufficiently large $M$ if $A\le\beta M$ and $z\ge0$
  ([Wide.power](../../Bounds/WidePower.lean)).

For the first estimate take a record test of length
$\lfloor z/(20(2K+1))\rfloor$. A missed deadline forces excess
odd parity in at least one test by [WideCheck](../../Bounds/WideCheck.lean).
Counting the records in the progression costs polynomial factors in
$M$, absorbed by the lower bound on $z$.
For small $A$ and small $z$, [WideMinor](../../Bounds/WideMinor.lean)
uses the [ordinary clock estimate](../recurrence/ternary-lean.md)
with parameter $\ln M$. Discard $x<2^M/M$ and absorb clock errors
using the strict margin in $C$. The remaining additive $O(1/M)$
in the exceptional fraction is affordable up to $D\ln M$ by decreasing
the exponential rate. Both ordinary visit bounds use only the three
standard Lean axioms.
