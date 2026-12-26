# An elementary 2-adic estimate for powers of three

## Formal result

[Bounds.Entropy.Padic.bound](../../Bounds/EntropyPadic.lean) is
unconditional. Its axiom audit reports propext, Classical.choice
and Quot.sound. Let $A,B$ be integers and let $H,L,k,v$ be natural
numbers with $H\ge1$, $|A|,|B|\le2^H$ and $k\le H2^L$. Then
$$
  2^v\mid A3^k-B,\qquad v\ge10^{12} H(L+1)^2
  \quad\Longrightarrow\quad A3^k=B.
$$
One can choose $L$ minimal. This has the same dependence on
$k/H$ as the two-logarithm estimate discussed in the
[grid note](grid.md), up to constants. No priority claim is intended.
The proof below uses polynomial algebra, pigeonholing, lifting the
exponent and Legendre's factorial bound. The grid application and
general sparse paths require separate arguments.

## Auxiliary moments

Set
$$
 M=128(L+1),\quad J=1024M,\quad I=HJ,\quad
 S_0=128I,\quad S_1=4096I.
$$
We have $11MS_1\le v$. If $k<I$, direct comparison of magnitudes
suffices. The cases $A=0$ and $B=0$ are also elementary. Otherwise
the exponents $n_{ij}=i+kj$ for $0\le i<I$, $0\le j<J$ are distinct
and at most $kJ\le I2^L$. Put
$$
 z_{ij}=3^i A^{J-j}B^j\equiv A^J3^{n_{ij}}\pmod{2^v},
 \qquad |z_{ij}|\le2^{3I}.
$$
[EntropyPadicMoment](../../Bounds/EntropyPadicMoment.lean) gives
integers $c_{ij}$ of absolute value at most $2^{8IM}$, not all zero,
with
$$
 F_s(m)=\sum_{ij}c_{ij}\binom{n_{ij}}s z_{ij}^m=0
           \quad(0\le m<M,\quad 0\le s<S_0).
$$
There are $MS_0=IJ/8$ equations. On the coefficient box from zero
to $2^{8IM}-1$, the forms have absolute value at most
$$
   2^{2I+I+8IM+(L+1)s+3Im}.
$$
Indeed $IJ\le2^{2I}$ and
$\binom ns\le(2^L)^s I^s/s!\le(2^L)^s\binom{I+s}s\le2^{I+(L+1)s}$.
Each form has at most $2^{16IM+2}$ possible values in the initial
range. Subtract a colliding pair.

## Weighted interpolation

[EntropyPadicJets](../../Bounds/EntropyPadicJets.lean) proves both
a coarse estimate and the following weighted one. Let $s$ be a
multiset of $T$ odd integers and $P$ an integer polynomial. Write
$w(z,y)=v_2(z-y)$ for $z\ne y$ and $w(z,z)=c$, where $c$ dominates
every off-diagonal weight. Set $b_s(z)=\sum_{y\in s}w(z,y)$.
Suppose that, at each $z\in s$ and $0\le i<\operatorname{mult}_s(z)$,
$$
    2^{T+b_s(z)}\mid[t^i]P(z+t).
$$
Then $2^{\max(0,T-j)}\mid[t^j]P(x+t)$ for every odd $x$ and every $j$.

Delete an occurrence of a node $y$ maximizing $b_s(y)$ by writing
$P=(X-y)Q+P(y)$. For the remaining multiset $u$, maintain precision
$T+b_u(z)-ci$ bits at order $i$, keeping $T$ fixed. The maximality
of $y$ means the remainder has sufficient precision at every other
node. At $z\ne y$ the order $i$ coefficient after subtraction of
the remainder is $(z-y)Q_i+Q_{i-1}$ with $Q_{-1}=0$. Division by
$z-y$ spends exactly the $w(z,y)$ bits released by deleting $y$.
The preceding coefficient has enough precision by induction on $i$
because $w(z,y)\le c$. At $y$ shift order by one. Reconstructing at
$x$ gains one bit per factor $X-y$ unless $t$ is chosen instead
of $x-y$, which happens at most $j$ times.

Take $S$ copies of each $3^m$ with $0\le m<M$, and $c=2M$.
[EntropyPadicCost](../../Bounds/EntropyPadicCost.lean) proves
$b_s(3^m)\le7MS$. Lifting the exponent applied at $2|m-m'|$
bounds the off-diagonal weight by $3+v_2(|m-m'|)$. The sum of the
valuation terms on each side is at most $v_2(M!)\le M$.

For $P(X)=\sum c_{ij}X^{n_{ij}}$ we have
$$
 F_s(m)\equiv A^{Jm}3^{ms}[t^s]P(3^m+t)\pmod{2^v}.
$$
Suppose vanishing has been proved for $s<S$ with $S_0\le S<S_1$.
The nonzero prefactors cost at most $3MS_1$ bits by magnitude.
[EntropyPadicPropagate](../../Bounds/EntropyPadicPropagate.lean)
applies interpolation at $x=3^m$ and recovers $2^{MS-S}\mid F_S(m)$.
Since $2I+I+8IM+(L+1)S+3Im<MS-S$, this proves exact vanishing.
Continue up through order $S_1-1$.

## Rectangular zero estimate

Let $R$ be the number of active columns $j$ in $c$, and put $N=IJ$.
Consider the $NR$ families of columns indexed by $a<N$, $r<R$,
$$
 Q_{a,r,j}(X)=\sum_i c_{ij}n_{ij}^r X^{i+a}.
$$
[EntropyPadicRank](../../Bounds/EntropyPadicRank.lean) proves their
linear independence over $\mathbb Q$. In a nontrivial linear
combination choose the least $a$ with some $d_{a,r}\ne0$. In each
active column let $i$ be its first nonzero entry. The coefficient of
$X^{i+a}$ in that column is $c_{ij}\sum_r d_{a,r}n_{ij}^r$. These
cannot all vanish because the polynomial of degree below $R$ would
have $R$ distinct roots. Thus we may isolate one active column $j_0$,
leaving a nonzero polynomial of degree below $N+I$, since killing all
the others imposes at most $(R-1)(N+I)<RN$ linear equations.

For each $m<M$ set $x=3^m$ and
$w_j=(A^{J-j}B^j)^m/x^{kj}$. Each weight is nonzero. The moment
equations imply that
$\sum_{ij}c_{ij}w_j X^{n_{ij}}$ vanishes at $x$ to order $S_1$.
Apply the same combination of operators $X^a(X\,d/dX)^r$ as in
the column elimination. Each loses at most $J$ orders of vanishing.
The result is the isolated polynomial times $w_{j_0}X^{kj_0}$,
a multiplier nonzero at $x$. Hence the isolated polynomial has
total root multiplicity at least $M(S_1-J)\ge N+I$, impossible.
This is [EntropyPadicZero](../../Bounds/EntropyPadicZero.lean).
