# Grid obstruction in Lean

## Checked scope

The [original grid argument](grid.md) has a stronger finite version.
See [Bounds.Entropy.Grid.sparse_support](../../Bounds/EntropyGridMark.lean).
It uses [the elementary 2-adic bound](jet-interpolation.md). In this
directory of proofs the axiom audit gives propext, Classical.choice
and Quot.sound. No assertion of an unrestricted path-length bound
follows from this obstruction.

A [Display](../../Bounds/EntropyGridSample.lean) is a specific witness
to a sparse equality
$$
  D x+\sum_{u=1}^J c_u 2^{j_u}3^{-i_u} = D y 2^B3^{-a}.
$$
Here $x,y,a,B,i_u,j_u$ are natural numbers, $D$ a positive integer
and $c_u$ integers. Require $J,D,|c_u|,2^{j_u}3^{-i_u},3^{i_u}2^{-j_u}
\le2^R$. The lemma named `display` obtains such a witness from
`Bounds.SparseEq` when $J,K\le2^R$.

Suppose $2^X\le x\le2^{X+1}$, $n+5X\le B$ and $1\le v\le X$.
All remaining parameters are natural numbers. Set $D_0=\lfloor X/v\rfloor+2$
and assume
$$
 D_0\le2^R,\quad D_0(6R+3w+12)\le H,\quad
 X\le H2^L,\quad 2\cdot10^{12}H(L+1)^2\le v.
$$
Then some $u$ with $c_u\ne0$ satisfies
$$
 n<j_u<n+5X,\qquad |j_u-(n+kv)|>w\quad\text{for every }k\ge0.
$$
Thus the obstruction applies on every translated window. The
quantity multiplying $D_0$ in the budget for $H$ has no drift term
of order $D_0$. We can choose $L$ as small as the displayed
inequality allows. This also avoids an unnecessary $\log X$ loss
when $H$ is large.

## The stronger array statement

[Grid.array_mark](../../Bounds/EntropyGridMark.lean) allows column
positions $\alpha_0<\cdots<\alpha_d\le X+H$ with consecutive gaps
at least $v$. Independently, choose any nondecreasing sequence of
row cutoffs $b_j$ with $b_0=0$, $b_{d+1}>X+H$ and
$n+\alpha_d+b_{d+1}\le B$. Replace $D_0$ in the hypotheses by $d+1$
and require $5R+3w+7<X$. Some $i,j\in\{0,\ldots,d\}$ and some $u$
satisfy
$$
 n+\alpha_i+b_j+w<j_u<n+\alpha_i+b_{j+1}-w .
$$
The regular case uses $\alpha_i=iv$, $b_j=jv$ and
$d=\lfloor(X+H)/v\rfloor$. A slot with zero coefficient may first
be moved to position zero.

## Argument

1. Write $\ell(m)=\lceil\log_3 2^m\rceil$ and
   $r(m)=3^{\ell(m)}/2^m\in[1,3]$. Independently rounding the row
   and column logarithms keeps their combined ratio bounded by 9
   even on large arrays. Let $Q_j=2^{b_{j+1}-b_j}$ and
   $P_j=3^{\ell(b_{j+1})-\ell(b_j)}$.
   Suppose the claimed mark does not exist. The
   [sampling lemma](../../Bounds/EntropyGridSample.lean) constructs
   integers $Y_{ij}$ with
   $$
     |Q_j Y_{ij} - T r(\alpha_i)r(b_j)|\le2^h,\quad
     h=5R+3w+7,\qquad 2^X\le T\le2^{X+h}.
   $$
   Here $T=r(n)2^{w+1}3^{R+w}Dx$. At the cut
   $n+\alpha_i+b_{j+1}-w-1$ all retained exponents are at most
   $n+\alpha_i+b_j+w$. The lower ratio inequality bounds their
   ternary exponents by $\ell(n)+\ell(\alpha_i)+\ell(b_j)+R+w$.
   [Ladder.divisible](../../Bounds/LadderDivisibility.lean) supplies
   integrality after the powers of three and two are cleared.
   The finite proof also handles negative cuts.

2. The jumps $Q_{j+1}Y_{i,j+1}-P_jY_{ij}$ are integers of size
   at most $2^{h+2}$ since $P_j/Q_j=r(b_{j+1})/r(b_j)\le3$.
   [Grid.mixed_relation](../../Bounds/EntropyGridRelation.lean)
   pigeonholes a nonzero integer vector $z_i$ with
   $|z_i|\le2^A$, $A=(h+R+5)d+1$, killing all $d$ jump rows.
   Consequently $U_j=\sum_i z_iY_{ij}$ satisfies
   $Q_{j+1}U_{j+1}=P_j U_j$. Coprimality implies
   $2^{b_{d+1}}\mid Q_0 U_0$. But
   $|Q_0U_0|\le2^{R+A+X+h+2}<2^{b_{d+1}}$, so $U_0=0$.

3. [Grid.no_relation](../../Bounds/EntropyGrid.lean) rules out
   even this single relation. Write $l$ for the highest nonzero
   index. Then $l>0$ because $Q_0Y_{00}\ne0$. The integer
   $$
     Z=\sum_{i\le l} z_i3^{\ell(\alpha_i)}2^{\alpha_l-\alpha_i}
   $$
   has absolute value at most $2^{\alpha_l-X+R+A+h}\le2^{2H}$
   by the row-zero relation and the sampling error bounds. Yet
   $Z\equiv z_l3^{\ell(\alpha_l)}\pmod{2^v}$, and
   $\ell(\alpha_l)\le X+H\le2H2^L$. The 2-adic estimate forces
   equality, impossible by $3^{\ell(\alpha_l)}\ge2^{\alpha_l}
   \ge2^v>2^{2H}$. The assembly of the two steps is
   [Grid.no_array](../../Bounds/EntropyGridMixed.lean).

## Limits

The theorem requires no regularity of positions outside the current
window. Within it, sparse marks at unrelated offsets can intersect
all the required interior strips. The proof provides no general
upper bound on how many such irregular windows can occur. A direct
equally spaced test of a prospective long trajectory must account
for this limitation.
