# Typical distances, near-diagonal pairs and the shortest loop

For the original relaxed rules, write $d(n,w)$ for shortest directed
distance and $d^+(n,w)$ for the shortest length of a **nonempty**
path. We require $3\nmid w$. Write $\ell(n)=d^+(n,n)$ on the units.
All the arguments here are outside Lean. The dependencies are the
[uniform pair bound](proof.md), [two](../speed/proof.md)
[directional](speed.md) speed theorems, and, for the last section,
their respective exception tradeoffs. We spell out separately where
linear forms in logarithms enter.

Set $F(t)=t^2\ln\ln t/\ln t$ for $t$ large, extended by a positive
constant at small nonnegative $t$. Put $L=\log_2 N$, and write
$c_F,c_R$ for the constants **per natural logarithm** denoted by
$c_*,c_{\rm rev}$ in those speed theorems.

**Results.**

1. For every sufficiently large unit $n$,
   $$
                  \ell(n)=d(n,1)+d(1,n)+O(F(\ln\ln n)).          \tag{1}
   $$
   This uses the classical lower bound for linear forms in two
   logarithms. In particular $\ell(n)/\ln n$ tends in natural density
   among units to $c_F+c_R$. Every shortest nonempty loop at $n$
   is a simple directed cycle, since repetitions allow shortening.
2. For independent $n,w\in[N,2N)$ with $w$ a unit, outside a fraction
   $O_A(L^{-A})$ for any fixed $A>0$,
   $$
           d(n,w)=d(n,1)+d(1,w)+O_A(F(\ln L)).                 \tag{2}
   $$
   There is also a deterministic affine-pair version with an explicit
   test for short paths. In particular for any fixed nonzero integer
   $h$, (2) with $w=n+h$ holds for **all** sufficiently large $n$
   with $3\nmid n+h$. Even at distance one on the number line the
   directed path usually has to do two long journeys.
3. For both independent pairs and the affine families specified below,
   the typical optimal length under a budget of $\lfloor\rho L\rfloor$
   exceptions is given in Section 3. The critical rate for logarithmic
   length is the **reverse** threshold $\rho_*>0.23$,
   including for nonempty loops. For fixed tolerance the unrestricted
   speed and all supercritical speeds have lower exceptional fractions
   $O(N^{-c})$ and upper exceptional fractions
   $O(\exp(-c'\sqrt{\ln N}))$.

## 1. Small intermediate states

For any path from $n$ to $w$ of length $T$ with $a$ ups and $b$
halvings, let $m$ denote its smallest state. The product rule gives
$$
 0\le \ln(w/n)-a\ln3+b\ln2
   = \sum_{U\ \text{at }y}\ln(1+1/(3y))\le T/(3m).             \tag{3}
$$
If the minimum is a nonunit then its next operation must be an up,
since $w$ is a unit and halving would lower the minimum. Thus there
is a unit $z$ on the path with $z\le3m+1$. Cut there. The two
triangle inequalities and the uniform bound give
$$
 d(n,1)+d(1,w)\le T + d(z,1)+d(1,z)
                     \le T+O(1+F(\ln(2m))).                    \tag{4}
$$
Conversely the path via 1 realizes the sum on the left as a length.
It is nonempty if at least one endpoint differs from 1.

For $n,w\in[N,2N)$ a shortest path has $T\le C L^2$ by the uniform
bound. For any fixed counts with this budget, (3) with $m>H$
restricts $\ln(w/n)$ to an interval of length $O(L^2/H)$. At fixed
$n$ this costs at most $O(1+NL^2/H)$ choices of $w$ in the band.
There are $O(L^4)$ count pairs. Taking $H=L^{A+7}$ shows (2)
by (4). Taking instead $H=N^\delta$ with $\delta>0$ fixed and
small shows that, apart from $O(N^{-c})$ of the pairs, **all**
paths up to the length bound have a unit of size at most
$3N^\delta+1$. This second estimate will be more useful for
probabilities at fixed tolerances.

## 2. Affine families

Take
$$
     n=A t+B,\qquad w=C t+D,\qquad N\le t<2N
$$
with fixed integer coefficients $A,C>0$, considering integral $t$
such that $3\nmid w$. Here is the only exception to the long-path
conclusion for $d^+$ in this family. Check whether there are
$a,b\ge0$, $a+b>0$ with $3^a/2^b=C/A$. There is at most one such
pair by unique factorization. If it exists, enumerate the finitely
many words with those counts. Test their affine constant terms
for equality of the output to $Ct+D$ and test legality on $At+B$.
These tests are periodic in $t$ modulo $2^b$, since translating
$t$ by this amount preserves all decisions. Where a word succeeds,
$d^+$ is bounded. Elsewhere we call the parameters **remaining**.
The unit and remaining tests select a fixed union of residue classes.

For remaining parameters every shortest nonempty path passes through
a unit at most $O(L^K)$ for some fixed $K$. In fact this holds for
**every** nonempty path of length at most $C_1 L^2$ for any fixed
$C_1$. The linear form
$$
                    a\ln3-b\ln2-\ln(C/A)
$$
is nonzero and so bounded away from zero by $\gg L^{-K_0}$ for some
constant $K_0$, by
[Baker and Wüstholz, *Logarithmic forms and group varieties*](https://doi.org/10.1515/crll.1993.442.19).
We use only the fixed-positive-rational case of the theorem.
Omit a term with logarithm zero, and combine powers of 2 and 3 if
the third logarithm is dependent. Since
$\ln(w/n)=\ln(C/A)+O(1/N)$ the claim follows from (3).
Taking $C_1$ large enough and applying (4) gives (2) with $d^+$
on the remaining classes. This proves (1) by taking $A=C=1$,
$B=D=0$, and treats $w=n+h$ as claimed. For the bounded cases a
successful word is eventually shortest, since any path with other
counts has to visit a unit of polylogarithmic size and this alone
requires an unbounded number of halvings.

In particular these deterministic estimates prove the speed assertions
without budgets on dyadic bands, by the two one-way theorems.
Apply them to each endpoint separately. A fixed positive-density
union of permitted parameter classes costs only a constant factor
in exceptional fractions because the two affine maps are injective.
There is no independence assumption between their two path lengths.
To see the specific tail estimates one can either transfer at a
small intermediate state as below, or in the affine case use the
deterministic error term directly. Summing the bands also gives
the natural-density statement for loops.

## 3. Optimal typical exception allocation

Use the notation $f,V$ of the [forward tradeoff](../speed/tradeoff.md)
and $f_R,V_R,\rho_*$ of the [reverse tradeoff](tradeoff.md).
Take either distribution described above, uniform independent pairs
with the target a unit, or uniform $t$ among the remaining classes
of a fixed affine family, assumed nonempty. Let $T_\rho$ be the
shortest nonempty length under at most $\lfloor\rho L\rfloor$
exceptions, with $+\infty$ if no path works. Write $\alpha=\log_2 3$.
For $\rho>\rho_*$ the limit in probability is
$$
 \frac{T_\rho}{L}\longrightarrow
 1+\frac1\alpha+
 \inf_{\substack{s>0,\ u>\rho_*\\s+u<\rho}}
       \left((1+\alpha)f(s)+(1+1/\alpha)f_R(u)\right).          \tag{5}
$$
For $\rho<\rho_*$ and every fixed $C_2$, the probability of
$T_\rho\le C_2L$ is $O(N^{-c})$. We make no assertion at equality.
The [polynomial obstruction](power.md#3-nonempty-loops-and-pairs)
strengthens this conclusion to a cutoff $N^\eta$ for some $\eta>0$.
The case of arbitrary length below threshold remains open.

For the upper bound take one allocation in (5) approximating the
infimum and concatenate optimal paths through 1. Both endpoints have
bit length $L+O(1)$, so strict slack absorbs rounding and the change
of logarithms. The two upper bounds apply separately and prove
the upper exceptional fraction in the statement.

For the lower bound, the infimum in (5) equals
$$
 \sup_{q\ge0}\left(
 (1+\alpha)V(q/(1+\alpha))
 +(1+1/\alpha)V_R(q/(1+1/\alpha))-q\rho\right).                \tag{6}
$$
Indeed take the two closed convex upward sets of policy pairs,
multiply the cost coordinates by their respective displayed factors,
and take their sum. It is closed since both sets lie in the
nonnegative quadrant and bounded sums require bounded summands.
Separation gives (6) just as in the forward proof. The strict
inequalities in (5) do not change the infimum in the interior,
by a small convex mixture with a strictly feasible pair of
allocations and, if needed, increasing either budget slightly.
For $\rho<\rho_*$ (6) is infinite.

Take any one fixed $q$ and consider only paths of length $\le C_2 L$.
With the polynomially small exceptions described above every such
path visits a unit $z\le3N^\delta+1$. For the affine case this
uses the bound in Section 2. Cut there. The first part from $n$
has forward gain at least $\log_2(n/z)$ because its normalized
offset is nonnegative. On the second, read backwards from $w$,
the maximum reverse gain $r_{\max}$ satisfies
$w\le 2^{r_{\max}}(z+C_2 L/3)$ by the reverse offset formula.
All states between the units $z,w$ are units. Hence both parts
reach gain at least $(1-2\delta)L$ in their respective directions
for large $N$.

Stop each part at the first such crossing from its own endpoint.
The two pieces are disjoint. On the forward piece the lower-bound
stage argument of [Section 3 of the forward tradeoff](../speed/tradeoff.md#3-transfer-and-attainment-of-policy-pairs)
gives charge $a+(q/(1+\alpha))e$ at least
$(V(q/(1+\alpha))-\epsilon)L$ outside a polynomially small fraction,
for sufficiently small $\delta$. That argument only uses gain
through the stopping level, so it applies uniformly without fixing
$z$. On the reverse piece apply (7) of [the reverse tradeoff](tradeoff.md)
at $q/(1+1/\alpha)$ to the doubling count with its exception charge.
The surrogate is bounded by actual exceptions. The identities for
length in terms of gain are
$$
    T_F=r_F+(1+\alpha)a_F,\qquad
    T_R=r_R/\alpha+(1+1/\alpha)b_R .
$$
Adding the estimates and subtracting $q\rho L$ gives the bound in
(5) with that term of the supremum, up to errors tending to zero
with $\epsilon,\delta$. Choose $q$ first for the prescribed tolerance
or length cutoff, then $\epsilon,\delta$. This proves the claimed
lower estimates, also at $q=0$ without an exception restriction.
Within the interior the limiting coefficient can be computed from
both sides by (5)–(6) using rational arguments.
