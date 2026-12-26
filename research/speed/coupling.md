# A finite tilted variation bound for ordinary Collatz

The theorem [Bounds.Coupling.family](../../Bounds/CouplingFamily.lean)
is the input for the [aggregation proof](aggregate.md). The proof
below is a different route from the survival estimate and multiscale
argument in [the earlier note](../recurrence/merge.md).

Let $U_b(x)$ count ups in the first $b$ ordinary shortcuts $D$ or $UD$.
For $x$ uniform in $[0,2^b)$, $w\in[0,1)$, allow the starting integer
$y$ to be any member of
$$
  3^a(x+w)\le y\le 3^a(x+w)+200,\qquad a\in\mathbb N.
$$
The choices of $a,y$ may use the entire input. For all $t>0$,
$$
 \mathbb E\exp\big[t(b/2-a-U_b(y))\big]\le\exp[C(1+t^2 b)]
$$
for an absolute $C$. The initial exponent $a$ is charged in the
saving. The proof never compares the infinite-time behavior of
individual integer trajectories.

## A one-sided difference

Let $q\in(0,1]$, $h=(1+q)/2$ and $s$ be odd. Put
$$
 P_b(d,X,Y,s)=\mathbb E\max
    \{q^{d+U_b(X+3^d s x)},q^{U_b(Y+s x)}\}.
$$
The second term alone has mean $h^b$. There is an absolute $K\ge1$
such that for $q\ge0.999$, $(1-q)K\le1$, $d\le1$ and
$|X/3^d-Y|\le201$,
$$
                 P_b\le h^b[1+(1-q)K].
$$
This is [CouplingPair.variation](../../Bounds/CouplingPair.lean)
in the namespace Bounds.Coupling. The one-sided cost of adding a
neighbor to the comparison is only $O(1-q)$ in normalized units.

To prove it use $A=\sqrt{|X/3^d-Y|}$ and the integer $W$ of
[LadderSingleWait](../../Bounds/LadderSingleWait.lean), also used in
the [one-exception policy](single.md). At $d\ge1$ this is the mean time
up to and including the first parity disagreement. Its exact formula
is
$$
 W=\sum_{i=0}^{\nu-1}[X\equiv Y\bmod 2^i]+2[X\equiv Y\bmod 2^\nu],
 \qquad \nu=v_2(3^d-1).
$$
Only the finite identities for this sum are used. It satisfies
$W\le d+4$. At $d=0$ its Lean definition gives 2.
Define
$$
 V=10^9(1-0.995^d)+0.99^d(A+4W).
$$
With $D=10^{22}$, $M=10^9+100+27(D+2)$ and
$R(l)=100M\,16^{D-l}$ for $0\le l\le D$, let $L=R(0)$.
Prove simultaneously by induction on $b$, when $(1-q)L\le1$,
$$
 \begin{aligned}
 P_b/h^b&\le 1+(1-q)(L+V),\\
 P_b(0,X,Y,s)/h^b&\le 1+(1-q)(L-R(Y-X))
                      &&(0\le Y-X\le D).
 \end{aligned}
$$
For $d\le1$ and $|X/3^d-Y|\le201$, one can take $K=L+2\cdot10^9$.
These constants are for existence.

## Positive gaps and large ties

Expose one bit of $x$. At positive $d$ the branches have second
state even and odd, in some order. Write $p,r$ for the two parities
on a branch. After the shortcuts the count gap is $d'=d+p-r\ge0$.
The paid factor in the maximum is $q^r$. The unread bits enter the
new inputs with slopes of ratio $3^{d'}$ and odd common factor $3^r s$.
The new signed displacement is
$$
 \frac{3^r}{2}\left(\frac X{3^d}-Y\right)
                 +\frac12\left(\frac p{3^{d'}}-r\right)
$$
where $X,Y$ include the low bit on the branch. Adding that bit
does not change the previous displacement. The square roots on
the even and odd branches are at most $0.71A+1$ and $1.23A+1$.
See [CouplingBranch](../../Bounds/CouplingBranch.lean) and
[CouplingGap](../../Bounds/CouplingGap.lean).

The branch potentials satisfy $V_e+qV_o\le(1+q)V$.
For agreement $d'=d$ and $W_e+W_o+2=2W$, $W_e\le W$.
For disagreement the gaps are $d+1,d-1$. The contribution
from the first term of $V$ to the slack is
$10^9(0.995)^{d-1}(1-0.995)(q-0.995)$. This covers all additive
errors from $A,W$, using $d(0.99)^{d-1}\le200(0.995)^{d-1}$.
The numerical inequalities are in
[CouplingPotential](../../Bounds/CouplingPotential.lean).
Averaging with $2h=1+q$ gives the
[positive gap step](../../Bounds/CouplingDrift.lean).

At a tie with displacement exceeding $D$, discard any paid common
factor and reorder the inputs if needed. The new gaps are at most
one. The sum of the new $A$ values is at most $1.94A+2$, since at
disagreement the smaller count came from an even state.
Thus $V_e+V_o+1+(1-q)L\le(1+q)V$ since $A\ge10^{11}$.
This covers the extra factor $1/h$ even if both branches require the
full induction bound. See [CouplingFar](../../Bounds/CouplingFar.lean).

## Bounded ties

For $l=Y-X\in[1,D]$ use [the short words](../../Bounds/CouplingMerge.lean)
for reducing the displacement with equal up counts in $j\le3$ steps.
The residue conditions are the ones in the earlier merge note.
An odd common slope lets us prescribe the required input bits.
After $j$ steps every continuation has gap at most 3 after reordering
and $V\le M$ by [CouplingPrefix](../../Bounds/CouplingPrefix.lean).
One continuation is a tie at some $l'<l$, with
$R(l')\ge16R(l)$. Averaging over at most eight children and dropping
the paid factors gives
$$
 P_b/h^{b-j}\le 1+(1-q)(L+M-2R(l)).
$$
This is at most $h^j[1+(1-q)(L-R(l))]$ using $R(l)\ge M+10$,
$h^j\ge1-3(1-q)$ and $(1-q)L\le1$. For $b<j$ and $l>0$ the
desired bound follows from $P_b\le1$. At $l=0$ the two paths
agree. See [CouplingReserve](../../Bounds/CouplingReserve.lean)
and [CouplingNear](../../Bounds/CouplingNear.lean).

## Summing over starts

Use as references $Y_a=3^ax+\lceil3^aw\rceil$.
Start with $q^{U_b(Y_0)}$. Add the positive parts of all increments
to the next reference and from each reference to its translates by
$0,\ldots,200$, including the exponent penalties. Exponents above $b$
cannot improve the first reference. At exponent $a$ each of these
202 increments has mean at most $q^a h^b(1-q)K$ by the pair estimate.
Their sum thus gives a mean at most $(1+202K)h^b$, including
the reference. See [CouplingLayer](../../Bounds/CouplingLayer.lean)
and [CouplingSum](../../Bounds/CouplingSum.lean).
Set $q=e^{-t}$. For $1000Kt\le1$ the hypotheses on $q$ hold and
$e^{t/2}h=\cosh(t/2)\le e^{t^2/8}$. For greater $t$ use the
deterministic bound $e^{tb/2}$. This proves the result with $C=1000K$.

Run `lake build Bounds.CouplingFamily` after the project setup.
All probability calculations are finite sums. No Brownian limit
or unproved coalescence estimate is needed.
