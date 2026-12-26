# An effective real separation bound for powers of 2 and 3

## Formal theorem

[Bounds.Entropy.Arch.bound](../../Bounds/EntropyArch.lean) proves the
following with only propext, Classical.choice and Quot.sound. If
$a,b,L,v$ are natural numbers, $1\le b\le2^L$, and
$v\ge10^{15}(L+1)^2$, then
$$
    3^b < 2^v |2^a-3^b|.
$$
This is a squared logarithmic bound in bits. Its contribution here is
an elementary formal proof. It makes no claim to an improved classical
irrationality measure.

## Proof

Factoring out $\gcd(a,b)$ preserves the proposed opposite inequality
because $|X^g-Y^g|\ge Y^{g-1}|X-Y|$ for nonnegative $X,Y$, $g\ge1$.
Work with coprime exponents. Comparison of powers handles $a\ge2b$.
Choose
$$
    M=512(L+1),\quad I=2048M,\quad S_0=256I,\quad S_1=8192I.
$$
We have $50MS_1\le v$. The integer gap handles $b<I$. Otherwise
$n_{ij}=bi+aj$ are distinct on $0\le i,j<I$. Put $z_{ij}=2^i3^j$.

[EntropyArchRectangle](../../Bounds/EntropyArchRectangle.lean) uses the
same [binomial pigeonhole argument](jet-interpolation.md) with exponent
bound $n_{ij}\le I2^{L+2}$, giving integers $|c_{ij}|\le2^{8MI}$, some
nonzero, with
$$
    F_s(m)=\sum c_{ij}\binom{n_{ij}}s z_{ij}^m=0
         \qquad (0\le m<M,\quad 0\le s<S_0).
$$

Suppose $2^v|2^a-3^b|\le3^b$. Let $u=2^{1/b}$, $w=32M/b$, and
$x_m=(u^m-1)/w$. As with gcd reduction,
$2^v|u^a-3|\le3$. The geometric sum gives
$1/(2b)\le u-1\le1/b$. The
[normalized nodes](../../Bounds/EntropyArchNodes.lean) lie in
$[0,1/16]$ and satisfy $x_j-x_i\ge(j-i)/(64M)$ for $j>i$.
For
$$
    P(X)=\sum c_{ij}(1+wX)^{n_{ij}},\qquad
    p_s(x)=[t^s]P(x+t),
$$
[EntropyArchMoment](../../Bounds/EntropyArchMoment.lean) compares
$F_s(m)$ with
$$
    (u^m/w)^s p_s(x_m)
    =\sum c_{ij}\binom{n_{ij}}s (2^i(u^a)^j)^m.
$$
The individual differences in the final powers, multiplied by $2^v$,
are bounded by $2^{6MI}$ from $u^a\le4$ and the geometric sum.
Hence for $s\le S_1$ the error of this formula as an approximation
to $F_s(m)$ is at most $2^{-28MS_1}$. At every order, absolute
values in the binomial expansion give
$$
 |p_s(x_m)|\le 2^{2I+8MI}(u^m+w)^{3bI}
          \le 2^{2I+8MI+204MI}=:A.
$$

Assume vanishing for $s<S$ with $S_0\le S<S_1$. Because $u^m/w\ge1$,
the first $S$ translated coefficients at all nodes have absolute value
at most $2^{-28MS}$. The weighted interpolation estimate below yields
$$
  2^{2MS} |p_S(x_m)|\le16^S(2+A).
$$
Now $u^m/w\le b\le2^L$, so the scaled coefficient has absolute value
at most $1/4$. Adding the approximation error forces $F_S(m)=0$ by
integrality. This is the step in
[EntropyArchPropagate](../../Bounds/EntropyArchPropagate.lean).
Continue through order $S_1-1$. Apply
[Padic.weighted_zero](../../Bounds/EntropyPadicZero.lean) with distinct
nodes $2^m$ and nonzero column weights $3^{jm}$. The proof uses the
[rectangular zero estimate](jet-interpolation.md#rectangular-zero-estimate)
with exponents $bi+aj$. A multiplicity at one of a polynomial
$Q(2^m X^b)$ pulls back to the same multiplicity of $Q$ at $2^m$
because $b2^m\ne0$. The impossible degree inequality is
$I+I^2\le M(S_1-I)$ against the strict upper bound $I+I^2$ on the
degree of the nonzero isolated column.

## Weighted interpolation

[EntropyArchJets](../../Bounds/EntropyArchJets.lean) works with a
multiset $s$ of nodes and distance weight
$$
 W(z,y)=\begin{cases}
 c & z=y,\\
 2/|z-y| & z\ne y.
 \end{cases}
$$
Take $c=128M$, so $1\le W\le c$, and set
$C_s(z)=\prod_{y\in s}W(z,y)$.

For $S$ copies of each node,
[EntropyArchCost](../../Bounds/EntropyArchCost.lean) proves
$C_s(z)\le2^{26MS}$. For a single copy each side contributes at most
$(128M)^k/k!\le2^{9M}$, and the diagonal at most $2^{8M}$.

With $\epsilon=4^{-MS}$, maintain the invariant
$$
 |p_j(z)| C_s(z)\le \epsilon c^j
         \qquad (j<\operatorname{mult}_s(z)).
$$
Delete a maximizing $y$ and write $P=(X-y)Q+P(y)$. For $z\ne y$ the
translated coefficients satisfy $(z-y)q_j=p_j-q_{j-1}$, where
$q_{-1}=P(y)$. Maximality controls this initial remainder. Induction
on $j$ then bounds each term on the right by $\epsilon c^j/C_s(z)$
because $W(z,y)\le c$. Dividing by $z-y$ gives exactly the new
invariant after removing $y$. At $y$ simply shift order by one.

At a fixed target node $x$, if $|p_j(x)|\le A$ at every order, the
relation $q_j=p_{j+1}-(x-y)q_{j+1}$ gives $|q_j|\le2A$ by descending
induction since $|x-y|\le1/16$. Reconstructing at $x$ by induction on
the size $T$ of the remaining multiset yields
$|p_j(x)|\le16^j(2\epsilon+A4^{-T})$. Apply this with $j=S,T=MS$.

