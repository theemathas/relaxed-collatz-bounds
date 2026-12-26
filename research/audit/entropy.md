# How many prefixes can force almost no net decrease?

Use the finite optimization problems in the two
[speed](../speed/proof.md) [theorems](../reverse/speed.md).
Put $\alpha=\log_2 3$. Define
$$
 \begin{aligned}
 h_{2,k}(x)&=k-\alpha A_k(x),\\
 h_{3,k}(x)&=k-B_k(x)/\alpha .
 \end{aligned}
$$
Here $A_k$ is the least number of ups through $k$ halvings, tested
on binary residues. $B_k$ is the least number of doublings through
$k$ inverse ups, preserving units, tested on ternary unit residues.
Thus $h_{p,k}$ is the largest gain measured in base $p$ at that
exact horizon. Work in $\mathbb Z_2$ for $p=2$ and
$\mathbb Z_3^\times$ for $p=3$, using the usual metric
$|x-y|_p=p^{-v_p(x-y)}$. For the finite counts use the
corresponding residues modulo $2^k$ or $3^{k+1}$.

**Theorem.** Let $N_p(k,t)$ count these residues with
$h_{p,k}\le tk$. As $t\downarrow0$, all four quantities
$$
 \begin{gathered}
 \liminf_k k^{-1}\log_p N_p(k,t),\qquad
 \limsup_k k^{-1}\log_p N_p(k,t),\\
 \dim_H\{x:\liminf_k h_{p,k}(x)/k\le t\},\qquad
 \dim_H\{x:\limsup_k h_{p,k}(x)/k\le t\}
 \end{gathered}                                                \tag{1}
$$
are $\Theta(t\ln(1/t))$. In fact each, divided by $t\ln(1/t)$,
has lower limit at least $1/\ln(4/3)$ when $p=2$, and at least
$1/\ln(5/2)$ when $p=3$. We have no matching leading constants
for the upper bounds. At $t=0$ all four quantities are zero,
although even the smaller set in the second line is uncountable.
[The ternary refinement](entropy-refinements.md) improves the
second lower constant to $1/\ln(3/2)$. The
[normal input construction](normal.md) gives uncountably many
digit-normal examples even in the zero-dimensional case.

A consequence for ordinary positive integers is that for all small
fixed $\epsilon>0$ and all sufficiently large $X$, at least
$$
                         X^{c\epsilon\ln(1/\epsilon)}          \tag{2}
$$
units $n$ in $[X,2X)$ satisfy
$$
       \tau(n)/\ln n\ge c_*+D-\epsilon,\qquad
       D=1/\ln2+1/\ln3 .
$$
Here $c>0$ is absolute. One may simultaneously require
$\ell(n)/\ln n\ge c_*+c_{\rm rev}+D-\epsilon$ for the shortest
nonempty loop. There is an analogous lower count for
$d(1,n)/\ln n\ge c_{\rm rev}+D-\epsilon$. The unrestricted
limsup of any of these lengths could be larger, or even infinite.

The lower constructions in (1) are elementary. Its upper bounds
use [the forward envelope](../recurrence/envelope.md) and
[the reverse decrease proof](../reverse/proof.md) together with
[the exact reverse horizon lemma](../recurrence/reverse-progressions.md#1-exact-inverse-up-budgets).
The transfer to (2) additionally uses the arithmetic progression
theorems and for loops the short-loop comparison, including their
Diophantine approximation inputs. All results here are outside Lean.

## 1. Two triangular constructions

### Binary

Start with $d_0=1$. Given arbitrary code bits $u_b\in\{0,1\}$,
set
$$
    q_b=\left\lceil\log_3(2^b/d_b)\right\rceil,\qquad
    d_{b+1}=d_b+u_b\,2^b/3^{q_b}.                              \tag{3}
$$
Then $1\le d_b\le2^b$, the integers $q_b$ are nonnegative and
nondecreasing since $d_{b+1}\le2d_b$, and $3^{q_b}d_b$ is
integral. Each nonzero update multiplies $d_b$ by a factor in
$(4/3,2]$.

Every legal signed word from $-d_b$ stays at most $-1$, using
the halving rule on even numerators. This holds initially for
negative integers. Suppose it holds at $b$ and we make an update.
Through $b$ halvings words from the old and new starts have identical
legality by their congruence modulo $2^b$, and all new outputs
are at most the old ones by positive slope. At halving $b$, for
a word with $a$ ups and ratio $R=2^b/3^a$, the old signed output
is $(C-d_b)/R$ with $C\ge0$. Hence $R\le d_b$ and $a\ge q_b$.
Consequently the new signed output is an integer. It stays at most
$-1$ thereafter. This includes the initial update $b=0$.

The code defines a 2-adic integer $x=\lim_b(-d_b)$, since
successive increments are divisible by $2^b$. Two codes first
differing at index $b$ give outputs differing by exactly valuation
$b$. Thus this is an isometry onto $\mathbb Z_2$, by bijectivity
at every finite precision. By lifting to $-d_k$ and applying the
same ratio inequality we have
$$
                            h_{2,k}(x)\le\log_2 d_k.            \tag{4}
$$
This is only an upper estimate on gain. For example $-35/27$
itself stays at most $-1$ under all signed paths. Its successive
forced ups reach $-26/9$, from which either immediate halving
gives $-13/9$ or an up gives $-23/3$. The remaining branches
are checked directly. But its code first makes a nonzero update
at $b=3$ and overshoots to $d_4=17/9$. Thus this growth test
cannot be inverted just by comparing the sizes of safe rationals.

### Ternary

Start with $z_0=1$. For digits $u_a\in\{0,1\}$ put
$$
    q_a=\left\lceil\log_2(3^a/z_a)\right\rceil,\qquad
    z_{a+1}=z_a+u_a\,3^{a+1}/2^{q_a}.                         \tag{5}
$$
Require $z_{a+1}\le3z_a$, taking digit zero if necessary.
Thus $q_a$ is nonnegative and nondecreasing and $2^{q_a}z_a$
is integral. The allowed nonzero factors lie in $(5/2,3]$.

Consider reverse paths starting on a dyadic rational, with inverse
ups legal on the first trit 1 when the result is also a unit.
From $z_a$ all such paths stay at least 1. This holds initially,
since a reverse path on positive integers keeping units cannot
reach zero. Inductively through $a$ inverse ups, old and new starts
have identical legality by the congruence modulo $3^{a+1}$ and
the new outputs are no smaller. At that horizon with $b$ doublings,
the old output is at most $2^b z_a/3^a$ by the sign of the reverse
offset, so $b\ge q_a$. Thus the new output is a positive integral
unit and the induction follows.

The limit $x=\lim_a z_a$ exists in $\mathbb Z_3^\times$.
Codes first differing at index $a$ give outputs differing by
exactly valuation $a+1$. Lifting to $z_k$ gives
$$
                             h_{3,k}(x)\le\log_3 z_k.           \tag{6}
$$

### The lower counts and dimensions

Take $g_2=4/3,\ g_3=5/2$ and fix a sufficiently small
$\xi>0$. For either prime, build codes with one nonzero digit
in each consecutive block of
$$
                       m=\left\lceil
                         \frac{\log_p(g_p+\xi)}{t}
                          \right\rceil
$$
indices, choosing its position so the growth factor there is
at most $g_p+\xi$. These are allowed updates in both constructions.
There are at least $c_\xi m$ choices at every block when $m$
is large. Indeed until that update the rational stays fixed.
The argument of the ceiling in (3) or (5) therefore advances by
an irrational increment, and the fractional parts giving an allowed
factor contain a fixed open arc just to the right of zero. Every
fixed open arc is hit with bounded gaps uniformly in starting phase,
by density of the irrational rotation and a finite subcover of
its translates on the circle.

For the finite count apply the rule on $\lfloor k/m\rfloor$
whole blocks and use zeros thereafter. Then (4) or (6) gives
$h_{p,k}\le tk$ and the codes give distinct residues. For the
infinite set use the rule on every block, giving
$\limsup h_{p,k}/k\le t$. Choose uniformly among the available
positions at each block. Any cylinder specifying $k$ code digits
has probability at most $(c_\xi m)^{-\lfloor k/m\rfloor}$, and
by the first-difference rule this bound holds for a ball of
radius $p^{-k}$ (binary) or $p^{-k-1}$ (ternary). This gives
Hausdorff dimension at least $\log_p(c_\xi m)/m$ by summing
the corresponding power of diameters over any cover, since a set
of given diameter lies in a ball of that radius. The same bound
holds for the lower limit of the finite count exponents. Let
$t\downarrow0$ and then $\xi\downarrow0$ to get the stated constants.

At $t=0$ use blocks with lengths tending to infinity, all long
enough to offer at least two choices. This gives uncountably many
points with upper limit at most zero. The codes identically zero
show the finite counts are at least 1.

## 2. Upper bounds on the number of residues

### Binary

For a positive representative $n$ use the notation $D_b,M_b$
of [the envelope proof](../recurrence/envelope.md). There,
equations (1), (3) and (8) give
$$
 D_k\ll 2^{h_{2,k}},\qquad
 D_{b+1}\ge(1+\eta)D_b\quad\text{whenever }D_{b+1}>D_b
$$
for some absolute $\eta>0$. The first assertion uses the witness
at exactly $k$ with ratio comparable to $M_k$. Thus there are
at most $C(1+tk)$ jumps before or at horizon $k$ when
$h_{2,k}\le tk$. Given their positions $b$ and the prior values,
each jump has only boundedly many possibilities. Indeed
$D_{b+1}-D_b$ is a positive multiple of $2^b/3^q$ where $q$ is
the larger denominator exponent of $D_b,D_{b+1}$, and
$2^b/3^q\gg D_b$ by the spacing proof. It is at most $D_b$,
so only boundedly many $q$ and multipliers work. Starting from
$D_0=1$, these data determine $D_k$ and so the residue
$n\equiv-D_k\bmod 2^k$. Therefore
$$
                 N_2(k,t)\le\sum_{j\le C(1+tk)}\binom{k}{j} C^j.
                                                                    \tag{7}
$$

### Ternary

For each class take a positive representative $n$ so large that
after any $j<k$ inverse ups every state reached by a legal reverse
path is still large enough to apply the reverse decrease construction.
This is possible by the lower bound $n/3^j-1/2$ on such states.

Take complete decreases until the first one bringing the cumulative
inverse-up count to at least $k$. Every decrease uses at least one
inverse up, has ratio $2^b/3^a$ in a fixed compact subinterval of
$(0,1)$ and so gains at least a fixed positive amount. By
[the exact horizon lemma](../recurrence/reverse-progressions.md#1-exact-inverse-up-budgets),
the gain through fewer than $k$ inverse ups cannot exceed
$h_{3,k}+O(1)$, since the horizon can be filled with bounded gain
loss. The number $m$ of decreases is therefore at most $C(1+tk)$.

We give details of the number of descriptions needed, since paying
a factor polynomial in $k$ for **each** decrease would lose the
dimension bound. Write one complete decrease with $a$ inverse ups
and $b$ doublings as $y'=R y-C_0$, $R=2^b/3^a$.
The [sparse decomposition](../reverse/proof.md#4-the-same-saving-in-the-reverse-direction)
writes $C_0/R$ as a sum of boundedly many terms
$$
              c\,3^i/2^j,\qquad c\in\mathcal F,\qquad
      i,j\ge0,\quad |j-\alpha i|\le C,\quad i\le a+C,          \tag{8}
$$
with $\mathcal F$ a fixed finite set of rationals. For the last
inequality recall the replacements in Sections 2–3 there. The
valuation at every new test is at least the inverse-up count of
the preceding switching path including the local continuations.
That count is at least the preceding valuation, since the switch
itself uses exactly the valuation. Direct success at the last
test uses at least its valuation minus five inverse ups, and a
final switch uses at least the valuation. Thus even the discarded
path counts occurring in (8) are at most $a+5$, with bounded local
terms absorbed in the constants.

For each decrease before the last, given $a$, the number of data
lists for (8) and $b$ is at most $C(1+a)^C$. Here $b$ has only
boundedly many possibilities by the ratio bounds. Write
$a_1,\ldots,a_{m-1}$ for these counts. Their sum is less than $k$,
so there are at most $\binom{k+m}{m}$ choices. For the last decrease
we need only the terms of (8) with $i\le k+C$, at cost $C(1+k)^C$.
Indeed the full identity gives $n$ modulo $3^k$ as the sum of the
displacements $C_0/R$ divided by the products of the earlier ratios.
The terminal term has valuation at least $k$. All omitted exponents
give valuation at least $k$ too, by enlarging $C$ for the fixed
denominators in $\mathcal F$. There are just three choices of the
last trit of $n$ beyond this precision.

By the arithmetic–geometric mean inequality applied to the
$m$ factors with parameters $a_1,\ldots,a_{m-1},k$, the total
count for given $m$ is at most
$$
           3\binom{k+m}{m} C^m (1+2k/m)^{Cm}.                 \tag{9}
$$

Using $\binom{n}{j}\le(en/j)^j$ in (7) and (9) proves both finite
upper bounds in (1), including exponent zero at $t=0$. For either
prime the set with lower limit $\le t$ is covered for every
$k_0$ by the union for $k\ge k_0$ of the cylinders counted at
$t+\epsilon$. At every exponent above the corresponding upper
count exponent, the sum of powers of the diameters tends to zero
geometrically as $k_0$ grows. Let $\epsilon\downarrow0$, proving
the two upper dimension bounds.

## 3. Many inputs near the known limsup lower bound

Take $p=2$ or $3$, write $p'=6/p$, $L=\log_p X$, and fix
$0<\delta<1/2$. Set $k=\lfloor(1-\delta)L\rfloor$ and use
the $N_p(k,t)$ residue classes from Section 1 or 2, with modulus
$M=2^k$ for $p=2$ and $M=3^{k+1}$ for $p=3$.
Let $(T_p(n),c_p)$ stand for $(\tau(n),c_*)$ or
$(d(1,n),c_{\rm rev})$ respectively. By the
[forward](../recurrence/progressions.md) and
[reverse](../recurrence/reverse-progressions.md) progression
theorems, uniformly for each class on units in the band,
$$
 \frac{T_p(n)}{\ln n}
      = c_p+\frac{k}{L}D
        -\left(c_p+\frac1{\ln p'}\right)
          \frac{h_{p,k}}L+o_P(1).                            \tag{10}
$$
Indeed for the binary case the forced count of ups through $k$
halvings is $(k-h_{2,k})/\alpha$ at its minimum. In the ternary
case the minimum number of doublings is $\alpha(k-h_{3,k})$.
Substitute in the two formulas there. For the other direction
the same progression theorems give $T_{p'}(n)/\ln n=c_{p'}+o_P(1)$
on these classes. In applying those theorems take the multiplier
range $H\le y<2H$ with $H=\lfloor X/M\rfloor$. This loses
or adds only boundedly many points per class and has the required
size with a smaller fixed positive free-bit proportion. Restricting
to units costs a bounded factor. Thus the fractions measured
on each progression separately remain valid on their union.

Choose $\delta=t=c'\epsilon$ with $c'>0$ sufficiently small.
By (10) the required directional lower bound holds on a fraction
tending to one of this union, with room for a fixed fraction of
$\epsilon$. The same applies simultaneously to the loop by
[the loop identity](../reverse/distances.md). There are at least
$X^{c\epsilon\ln(1/\epsilon)}$ such integers by (1) and the
number of points per progression, taking a small enough $c$.
This proves (2).
