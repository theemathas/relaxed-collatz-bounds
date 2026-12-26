# A power of the logarithm saved by listing possible cancellations

Write $L=\log_2 n$. For all sufficiently large $n$ we obtain
$$
 \boxed{\quad \tau(n)=O\left(\frac{L^2}{(\ln L)^\delta}\right).\quad}
$$
The elementary argument gives $\delta=1/(1+\log_2 3)$.
Using the classical lower bound for a nonzero linear form in
$\ln 2,\ln 3$ gives $\delta=1/(1+\log_3 5)$, about $0.406$.
This improves [the earlier reduction](halving.md). The exponent on
$L$ is still $2-o(1)$.

As in that note the path input is Sections 1–3 of the
[historical draft](../initial/Proof.md), including its finite lemmas and
[upstream Proposition 1.2](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex).
The additional estimates below are mathematical arguments outside Lean.

## 1. Obtaining a matrix

Let $p=\log_2 3$ in the elementary version or $p=\log_3 5$ in the
version with linear forms in logarithms. Let
$$
 m=\lfloor c(\ln L)^{1/(p+1)}\rfloor,\qquad M=\lceil K_0m\rceil,
$$
where $K_0$ is a sufficiently large absolute constant and $c>0$ is
sufficiently small. Use the sequence of fixed-factor decreases
in [the path input](halving.md#path-input). Start a new block whenever
the current block reaches $3L$ halvings or $m$ decreases, testing at
the end of each decrease. Call a block expensive if it reaches $3L$
halvings. Every block costs $O(L)$ because each decrease costs $O(L)$,
the number of halvings before the last decrease is below $3L$, and
each final ratio exceeds 1. There are $O(L/m)$ other blocks including
a possible incomplete one, so it suffices to rule out $L/m$ or more
expensive blocks.

Assume there are at least that many. In each such block write
$$
 x+\sum_{j=1}^s c_j u_j=(2^B/3^A)Y,\qquad
 B\ge 3L,\quad u_j=2^{b_j}/3^{a_j},\quad s\le M.
$$
Here $x$ and $Y$ are the start and end, and $A,B$ are the cumulative
counts within the block. By the path input, the $c_j$ come from a
fixed finite set, $2^{-M}\le u_j\le2^M$, and $a_j,b_j$ are nonnegative
integers bounded by $C_1 L$. Each term from one decrease uses at most
$O(L)$ exponents even counting discarded loops. It is multiplied only
by ratios of earlier decreases whose total counts are $O(L)$.

Sort the terms in each row by $b_j$. Fix $s$, the coefficient list
and the bins of the $b_j$ at width $L/(100M)$ by taking a most
frequent record. There are only $\exp(O(M))$ possible records. The
sorted list of bins is a multiset of at most $M$ elements drawn from
$O(M)$ possibilities, so this follows from the binomial bound.
Keep $r$ rows, where
$$
 L\,2^{-C_2 M}\le r=O(L).
$$
The corresponding positive starts $x\le2^L$ satisfy geometric
separation. Consecutive $\log_2 x$ differ by at least an absolute
constant $\gamma>0$ in magnitude.

By [the exact determinant argument](halving.md#an-exact-real-linear-relation)
we have, on all these rows,
$$
 x=\sum_{j=1}^g\lambda_j u_j,\qquad 1\le g\le M, \tag{1}
$$
for fixed real coefficients, using a subset of the original columns
and relabeling. To recall the argument, if $x$ increases rank, use it
with a basis of normalized unit columns in a nonsingular square minor.
The bin width $w=L/(100M)$ gives each normalized column a common
denominator dividing $2^{\lceil w\rceil}3^{\lceil(w+2M)/\alpha\rceil}$
where $\alpha=\log_2 3$. Replacing $x$ by the right hand side of the
block identity preserves the determinant and gives 2-adic valuation
at least $3L-M\lceil w\rceil$. The original odd denominator and this
valuation force magnitude at least $2^{3L-2Mw-O(M^2)}$, but expansion
of the original minor gives at most $2^{L+O(M^2)}$.

The rest concerns only (1), the unit bounds, the exponent bounds and
geometric separation. In particular it does not require a sign rule on
the coefficients.

## 2. Counting the results of a single cancellation

A group of original indices is represented by its least index. Its
term is $\lambda u$ for the unit column $u$ of that index and a
coefficient $\lambda$ which may now depend on the row. We will give
each group a finite list of possible coefficients, without fixing a
single choice globally.

For a group size $s\in[1,M]$ put
$$
 f_s=A_0 M(s^p-s),\qquad D_s=r\,2^{-f_s-3M}.
$$
Here $A_0$ is a large absolute constant chosen before $c$. By making
$c$ small we ensure $f_M\le(\log_2 L)/4$, hence
$D_M/2^M\ge\sqrt L$ for sufficiently large $L$.

Take $k\ge2$ disjoint groups of sizes $s_1,\dots,s_k$ with **fixed**
nonzero coefficient choices $\lambda_i$ and representatives $u_i$
(relabelled locally). Let $P=\max_i|\lambda_i|$ and mark an index
attaining it. Fix any integer $1\le S\le\min_i s_i$ and set
$$
 d_j=2^{j-M-1}D_S\qquad (1\le j\le M).
$$
Consider rows on which
$$
 \left|\sum_{i=1}^k\lambda_i u_i\right|\le P2^{-d_k}
 \tag{2}
$$
and every proper subset of size $j$ containing the mark has magnitude
**greater** than $P2^{-d_j}$. We claim that the number of possible
tuples $(u_i/u_1)_{i=2}^k$ on these rows is bounded by
$$
 2^{(k-1)f_S+O(k M)}. \tag{3}
$$

Divide each row by $u_1$ and bin the $k-1$ differences $b_i-b_1$ at
width $h=d_k/(100k)$. Each difference has $O(1+L/h)$ bins. Since
$\log_2(1+L/h)\le f_S+O(M)$, their total number satisfies (3).
Within each cell the columns $v_i=u_i/u_1$ are units of real size
between $2^{-2M}$ and $2^{2M}$.

Subdivide the cell until the columns fall into proportional classes
with linearly independent representatives. Start with singleton classes.
If the representatives are dependent, take a nontrivial rational
dependence, possible because all entries are rational. In each row the
least 2-adic valuation among nonzero summands of this dependence must
occur at least twice. Partition the rows by one such pair (breaking ties
arbitrarily) and by the difference in their exponents of 3. The pair
fixes their exponent difference at 2, and hence there are only $O(M)$
choices at 3 by the real size bounds. The two columns are proportional
on each part, where we merge their classes and retest dependence.
At most $k$ rounds give at most $(C M^3)^k$ parts, absorbed in (3).

In any nonempty final part normalize the representatives by their
values on a common anchor row. Their entries are bounded by $2^{4M}$,
with common denominator dividing
$$
 2^{\lceil h\rceil}3^{\lceil(h+4M)/\alpha\rceil}.
$$
A nonsingular square minor has absolute determinant at least
$2^{-2kh-O(kM)}$, and its cofactors are at most $2^{O(M^2)}$.
The sum in (2) divided by $u_1$ has magnitude at most $P2^{-d_k+M}$.
Solving with the minor by Cramer's rule and multiplying back by $u_1$
bounds each class's contribution to (2), on every row of the part, by
$$
 P\,2^{-d_k+2kh+O(M^2)}\le P\,2^{-d_{k-1}}.
$$
The class containing the mark cannot be proper, by the assumed
minimality. Hence all the $v_i$ are proportional to $v_1=1$.
The tuple is constant on the part. This proves (3) while accounting
for **all** the rows on which (2) is minimal.

**Optional improvement for pairs.** When $k=2$ we may replace the
$(k-1)f_S$ in (3) by zero. Label the marked term first. From (2),
$\lambda_2(u_2/u_1)/\lambda_1$ differs from $-1$ by at most
$2^{-d_2+M}$. Two different possible ratios would thus have a quotient
$2^v3^w\ne1$ with $|v|,|w|=O(L)$ and
$|v\ln2+w\ln3|\ll2^{-d_2+M}$. This contradicts the lower bound
$|v\ln2+w\ln3|\gg L^{-C}$ for nonzero forms from
[Baker and Wüstholz, *Logarithmic forms and group varieties* (1993)](https://doi.org/10.1515/crll.1993.442.19).
Only fixed positive rational bases 2 and 3 are used.

## 3. Lists for all possible reductions

Before choosing a row to reduce, form a list for every nonempty subset
of the $g$ original indices. For a singleton it consists of its
coefficient from (1). For a subset of size $s\ge2$, consider every
partition into $k\ge2$ groups, ordered by least index, so that the first
representative also represents the union. For all choices of nonzero
coefficients from their previously formed lists, marks, and $S$ as in
Section 2, put on the new list each value
$$
 \sum_{i=1}^k\lambda_i(u_i/u_1)
$$
obtained on a row satisfying (2) and its minimality condition.
This allows the replacement of the $k$ terms by one with exactly the
same value on that row.

**List bound.** Every size-$s$ list has at most $2^{f_s}$ entries.
To prove it inductively, let $z=\min s_i$. There are at most
$k^s$ ordered partitions for given $k$, and at most $M^2$ choices for
mark and $S$. Using (3), the log base 2 of the count at given $k$ is
at most the maximum over its size patterns of
$$
 \sum_i f_{s_i} + e_k f_z + O(kM), \qquad
 e_k=k-1
$$
with $e_2=0$ instead if using the optional improvement. These constants
in $O(kM)$ are independent of $A_0$ and $c$. By increasing any argument
from $z$ one can only increase
$(\sum_i s_i)^p-\sum_i s_i^p$, so
$$
 s^p-\sum_i s_i^p\ \ge\ (k^p-k)z^p .
$$
In both versions $k^p\ge 2k-1$ whenever $e_k=k-1$, by convexity
starting at $k=2$ or $k=3$ respectively. Hence
$$
 f_s-\sum_i f_{s_i}-e_k f_z
 \ge A_0 M\big((k^p-k-e_k)z^p+e_k z\big)
 \gg A_0 M k.
$$
This also holds for the improved pair case since $2^p>2$.
Take $A_0$ sufficiently large to pay for the overhead and the sum over
$k$. This completes the induction.

## 4. A row where reduction is impossible

For every nonzero coefficient $\lambda$ on every list of size-$s$
**groups**, exclude rows with
$$
 \big|\log_2 x-\log_2|\lambda|\big|\le D_s .
$$
By geometric separation and the list bound, the total excluded is at
most
$$
 \sum_{s=1}^g \binom gs\,2^{f_s}(1+2D_s/\gamma)
 \ll 2^M r\,2^{-3M}=o(r).
$$
Fix a remaining row. We will use only this row.

Start with (1) and the singleton groups. Drop every zero coefficient
and every term whose current coefficient satisfies
$|\lambda|<x\,2^{-D_s}$, where $s$ is its group size. Over the whole
process at most $M$ disjoint groups can be dropped, so the accumulated
error is at most $M2^{M-D_M}x=o(x)$. In particular the sum of active
terms always has absolute value between $x/2$ and $2x$.

All coefficients still active have $|\lambda|>x\,2^{D_s}$ by the row
choice. Let $S$ be the **smallest group size still active**, and mark a
term of maximum coefficient magnitude $P$. Then $P>x2^{D_S}$, by
considering even just a size-$S$ group. For $d_j$ defined with this $S$,
the full set of $j$ active terms satisfies the cancellation test
$|\sum\lambda_i u_i|\le P2^{-d_j}$ since $d_j\le D_S/2$.
Choose a subset containing the mark of **minimum cardinality** that
passes its corresponding test. It cannot be a singleton because
$u_i\ge2^{-M}>2^{-d_1}$. By construction its exact merged coefficient
on this row belongs to the list for its union. Merge and repeat.

This strictly reduces the number of active groups, but an empty set
and a singleton are both impossible. This contradiction rules out the
assumed number of expensive blocks. The block accounting in Section 1
now proves the stated bound.

The main restriction here is that the initial number of row types and
the number of potential cancellations are exponential in powers of
the number of terms. Replacing that dependence by a polynomial would
require additional control beyond the argument above.
