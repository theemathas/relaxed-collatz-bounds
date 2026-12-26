# Jet interpolation and a possible elementary grid argument

## Lean status

[Bounds.Entropy.Padic.jet_bound](../../Bounds/EntropyPadicJets.lean)
is formalized. It uses only propext, Classical.choice and Quot.sound.
The rest of this note is a proposed application, outside the Lean
results tally. The target is weaker than the published estimate
used in [the grid argument](grid.md). An elementary proof would
make it possible to address some of those patterns in Lean without
formalizing the deeper estimate.

Let $s$ be a multiset of $T$ integers with pairwise distances at
most $2^c$, let $x\in\mathbb Z$ have the same parity as each of
them and let $P\in\mathbb Z[X]$. Suppose
$$
    2^{(1+c)T}\mid [t^j]P(y+t)
    \qquad(y\in s,\quad 0\le j<\operatorname{mult}_s(y)).
$$
Then $2^{\max(0,T-j)}\mid[t^j]P(x+t)$ for all $j$.

The proof deletes one occurrence of $y$ by writing
$P=(X-y)Q+P(y)$. With $r$ occurrences remaining, maintain precision
$T+c(r-j)$ bits at order $j$. At another node $w$, the $j$th
coefficient of $(w-y+t)Q(w+t)$ is $(w-y)Q_j+Q_{j-1}$ with
$Q_{-1}=0$. The previous coefficient has the needed divisibility
by induction on $j$, and dividing by $w-y$ loses at most $c$ bits.
At $y$ itself shift the order by one. Reconstructing at $x$ gains
a factor of two per factor $X-y$ unless $t$ is chosen instead of
$x-y$, which happens at most $j$ times.

## Proposed continuation

For integers $A,B$ with $A$ odd, $|A|,|B|\le 2^H$, $H\ge1$, and
$1\le k\le 2^L$, $L\ge1$, set
$$
 M=128(L+1),\quad J=1024M,\quad I=HJ,\quad N=IJ,\quad S_0=128I .
$$
Aim to show that $2^v\mid A3^k-B$ with $v\ge(1+2M)MN$ forces
$A3^k=B$. This would give a bound of order $H(1+\log k)^4$ in the
nonzero case. If $k<I$, direct comparison of magnitudes suffices.
Otherwise the exponents $n_{ij}=i+kj$ for $0\le i<I$, $0\le j<J$
are distinct and at most $2^{2L}$. Put
$$
 z_{ij}=3^i A^{J-j}B^j\equiv A^J3^{n_{ij}}\pmod{2^v},
 \qquad |z_{ij}|\le 2^{3I}.
$$
Look for integers $c_{ij}$ of absolute value at most $2^{8IM}$,
not all zero, such that
$$
 F_s(m)=\sum_{ij}c_{ij}\binom{n_{ij}}s z_{ij}^m=0
           \quad(0\le m<M,\quad 0\le s<S_0).
$$
There are $MS_0=N/8$ equations. On the coefficient box from zero
to $2^{8IM}-1$, each left side has absolute value at most
$N2^{11IM+2Ls}$, hence fewer than $2^{16IM}$ possible values in
the initial range. Subtract a colliding pair.

For $P(X)=\sum c_{ij} X^{n_{ij}}$ one has
$$
 F_s(m)\equiv A^{Jm}3^{ms}[t^s]P(3^m+t)\pmod{2^v}.
$$
Suppose vanishing has been proved for $s<S$, $S_0\le S<N$.
Apply the Lean interpolation lemma to $S$ copies of each $3^m$
for $0\le m<M$, taking $c=2M$ and $x=3^m$ in turn. The odd
prefactors may be canceled. Thus $2^{MS-S}\mid F_S(m)$.
The same size bound $N2^{11IM+2LS}<2^{MS-S}$ should now force
the next exact vanishing. At $S=N$, the equations with $m=0$
give the invertible binomial evaluation matrix on $N$ distinct
nodes, contradicting the nonzero choice. A short way to formalize
this last step is induction eliminating the node $a$ by replacing
$c_{ij}$ with $(n_{ij}-a)c_{ij}$ and using
$$
 n\binom ns=s\binom ns+(s+1)\binom n{s+1}.
$$
The proposed continuation still needs its own formal proof and
review. In particular the general sparse path problem allows
arbitrary off-grid positions.
