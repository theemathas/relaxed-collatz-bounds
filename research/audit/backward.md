# An obstruction to bounded backward interval schemes

Consider a prospective use of the
[upstream criterion](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex)
at large overall ratio $R=2^b/3^a$. With offsets as in
[the historical draft](../initial/Proof.md), let
$$
 t=C/R=y-x/R.
$$
If $y=1$ and one can freely choose $t$ in a fixed subinterval of
$(0,1)$, the required relative accuracy of $R$ is only constant. A
tempting approach would be to remove a long suffix backwards, keeping
$t$ bounded while reducing $R$, until the offset is small enough to
apply the criterion. Removing a final $D$ doubles both $y$ and $t$.
Removing a final $U$ applies $z\mapsto(z-1)/3$ to both. Throughout
these removals require $y$ to be a positive integer coprime to 3, as
is needed for a remaining word with an up step. Require also
$0\le t\le H$ for a fixed $H>0$.

**Proposition.** Fix a residue class of units $y\bmod 3^k$, $k\ge1$,
and any nonempty open interval $I\subset(0,H)$. There are a smaller
open interval $I'\subset I$, a subprogression of that class, and an
integer $J$ such that **no** simultaneous backward path starting
anywhere in $I'$ and this subprogression and respecting both requirements
can use $J$ inverse up steps.

In particular there is no nonempty finite list of such interval
windows indexed by fixed ternary precision on $y$ that guarantees
continuation indefinitely by backward steps within the bounds.
The proposition allows arbitrarily large fixed $H$, and the failed
inputs still include arbitrarily large positive $y$. It leaves open
methods that use more information about $y$, allow unbounded $t$, or
also change the starting endpoint.

## Proof

Take a positive dyadic rational $r=p/2^s$ in $I$ congruent to the
prescribed $y$ modulo $3^k$. One can make $s$ arbitrarily large
because the spacing is $3^k/2^s$. Choose $\epsilon>0$ with
$2\epsilon<2^{-s}$ and $I'=(r+\epsilon,r+2\epsilon)\subset I$.
Restrict $y$ further by $y\equiv r\pmod{3^{k+J}}$, where $J$ will
be specified below. This is a congruence on positive integers since
2 is invertible modulo 3.

Track $r$ by the same affine steps as $t,y$. At a prefix with $a\le J$
inverse ups and $b$ doublings denote the three current values by
$r',t',y'$. Then
$$
 r'=y'+2^b(r-y)/3^a,\qquad t'-r'=(t-r)2^b/3^a.
$$
Thus $r'$ has denominator dividing $2^{\max(s-b,0)}$ and is a unit
modulo 3. In particular it cannot equal zero. While $b\le s$, if
$r'<0$ then $r'\le-2^{b-s}$, whereas $t'-r'<2^{b-s}$, contradicting
$t'\ge0$. After the $s$-th doubling the tracked $r'$ is a positive
integer. It stays positive since the permitted maps preserve
nonnegativity on positive integers, integrality here is guaranteed
by the formula, and zero remains excluded. Consequently
$$
 H\ge t'>\epsilon\,2^b/3^a.
$$

On the other hand, if the path makes $J$ inverse ups, let $t_i$ be
the value immediately after the $i$-th and $b_i$ the number of
doublings since the preceding inverse up (from the start if $i=1$).
With $t_0=t$,
$$
 \frac{2^{b_i}}3=\frac{t_i+1/3}{t_{i-1}},\qquad
 \frac{2^{b_1+\cdots+b_J}}{3^J}
 =\frac{t_J+1/3}{t_0}
   \prod_{i=1}^{J-1}\left(1+\frac1{3t_i}\right)
 \ge \frac1{3H}\left(1+\frac1{3H}\right)^{J-1}.
$$
All intermediate denominators are positive since a zero could not
precede a further inverse up. Choose $J$ so that the lower bound
exceeds $H/\epsilon$. This contradicts the previous display.
Moreover no such path can continue indefinitely by doublings
alone, since $t'>0$ at every feasible prefix.

The small gap $t-r$ is important. A positive dyadic $r$ followed
backwards without this comparison can become negative, as happens
for $r=1/4$ under one inverse up.
