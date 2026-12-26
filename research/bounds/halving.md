# A stronger elementary bound by discarding negligible terms

For $L=\log_2 n$ and **every fixed** $0<c<\sqrt{2\ln 2}$ we get
$$
 \tau(n)=O_c\!\left(L^2 \exp(-c\sqrt{\ln\ln L})\right).
 \tag{1}
$$
This counts every operation. The saving grows faster than every fixed
power of $\ln\ln L$, but slower than every positive power of $\ln L$.
In particular (1) still has exponent $2-o(1)$ in the bit length.

The only path input is the decrease construction in Sections 1–3 of
[the draft](../initial/Proof.md), using its finite checks and
[upstream Proposition 1.2](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex).
We include the sparse expansion and determinant argument so
that this note does not require either the Subspace Theorem or the
draft's Section 6 reduction. The idea of arranging expensive blocks
in a matrix comes from Section 6. The change is to allow small relative
errors in the real linear relation **after** the divisibility argument.
This lets us halve the number of columns at every reduction.

## Path input

Work above a fixed large threshold. In each decrease from $x$ to $y$,
write $R=2^b/3^a$ and $Ry=x+C$. By the construction, for absolute
constants $K$ and $\theta<1$,
$$
 y\le\theta x,\quad 1<R\le K,\quad a+b\le K\log_2 x .
$$
The offset $C$ is a sum of a bounded number of terms
$c_j2^{b_j}/3^{a_j}$ with coefficients in a fixed finite set of
rationals, $a_j,b_j\ge0$, $a_j+b_j=O(\log x)$ and
$|b_j-\alpha a_j|=O(1)$, where $\alpha=\log_2 3$.

Indeed, all bounded-count words allow such a description. In a shadow
round the starting displacement $d$ is initially from a finite list.
After the loop, extra halving and some bounded local words with
combined ratio and offset $(s,E)$, the offset is $d+r_0(E-1/2)$.
At another shadow of displacement $e$, replacement uses
$d'=d+r_0(E+se-1/2)$. Here $r_0$ is the cumulative ratio just after
the extra halving and is bounded above and below by positive constants.
Each such round adds one term with a coefficient from a finite list.
A replacement ending successfully has offset $d'-R_f v$ with $v$
from a bounded signed suffix, including the empty case. A success
straight out of the first shadow uses $d-R$. There are boundedly many
rounds, and their counts, including those of discarded paths, are
$O(\log x)$. No bound on the intermediate ratios inside a loop is needed.

Group $m$ consecutive decreases into one block and set
$M=\lceil K_0m\rceil$ for a sufficiently large absolute $K_0$. For
every full block, with start $x$, end $Y$ and total counts $A,B$,
$$
 x+\sum_{j=1}^s c_j u_j=(2^B/3^A)Y,\qquad
 u_j=2^{b_j}/3^{a_j},\quad s\le M,\quad
 0\le a_j,b_j\le ML,\quad 2^{-M}\le u_j\le 2^M . \tag{2}
$$
This uses the same finite coefficient set for **all** $m$, since
concatenation multiplies each term by the product of previous ratios,
absorbed in its exponents. Any subsequence of block starts decreases
by a factor at most $\theta$ between adjacent rows.

## An exact real linear relation

Put $m=\lfloor\exp(c\sqrt{\ln\ln L})\rfloor$. A full block is expensive
if $B\ge3L$. Suppose that there are at least $L/M^2$ such blocks.
By taking a most frequent choice, fix $s$ and all the $c_j$, and put
each column's $b_j$ in a fixed bin of width $H=L/(100M)$.
There are $\exp(O(M\ln M))$ possible records since each column needs
$O(M^2)$ bins. This leaves at least $L\exp(-O(M\ln M))$ rows.

Normalize any column by its value in a chosen row. If the bin width is
$w$, the normalized entries have absolute value at most $2^{2M}$
and a common denominator dividing
$$
 2^{\lceil w\rceil}3^{\lceil(w+2M)/\alpha\rceil}.
 \tag{3}
$$
This follows by bounding the ranges of the two exponents separately.

The vector of starts $x$ lies in the real span of the unit columns.
Otherwise form a nonsingular square minor with the $x$ column and
$g\le M$ normalized columns forming a basis of the unit columns.
Its absolute determinant is at most $2^{L+O(M^2)}$ by expansion.
Adding the sum in (2) to the first column leaves the determinant
unchanged, as that sum lies in the span of the other columns. Thus
its 2-adic valuation is at least $3L-g\lceil H\rceil$. Before the
addition, (3) shows that the odd part of its denominator divides
$3^{g\lceil(H+2M)/\alpha\rceil}$. Hence a nonzero determinant would
have magnitude at least $2^{3L-2gH-O(M^2)}$, impossible for large $L$.
We have an exact real relation $x=\sum_{j=1}^g\lambda_j u_j$ for
$1\le g\le M$ using original, unnormalized columns.

## A reduction that at least halves the dimension

In this step the only input is a real linear combination on $r$ rows
$$
 \left|x-\sum_{j=1}^g \lambda_j u_j\right|\le \eta x
 \quad (0\le\eta<1/2).
$$
We keep using original unit columns, the bounds (2) and geometric
separation of the positive starts. Assume $r\ge\sqrt L$, justified
below. Drop zero coefficients. Set
$$
 D=\frac{r}{C_0 M},\qquad h=\frac{D}{100g}
$$
where $C_0$ is a fixed sufficiently large constant depending on
$\theta$. In particular $D/M^2\to\infty$.

1. Delete every row for which
   $|\log_2 x-\log_2|\lambda_j||\le D$ for some $j$. Since consecutive
   $\log_2 x$ differ by at least $-\log_2\theta$, at most
   $g(1+2D/(-\log_2\theta))\le r/2$ rows are deleted.
   On a subset of at least $r/(2(g+1))$ rows, the same coefficients
   are large, meaning $|\lambda_j|>2^D x$. This uses the nested
   threshold sets as $x$ decreases. All other coefficients are smaller
   than $2^{-D}x$. Drop these terms, increasing the relative error
   by at most $M2^{M-D}$. We will keep the total error below $1/2$.
   Some large term must remain.

2. For each surviving column restrict $b_j$ to a bin of width $h$,
   losing a factor at most $(1+ML/h)^g$ up to an absolute factor
   per column. Partition the surviving columns into groups
   proportional on a further subset of rows, with linearly independent
   representatives. To do this, start with singletons. If the current
   representatives are dependent, take a nonzero rational dependence.
   On every row the least 2-adic valuation among its nonzero summands
   occurs at least twice. Restrict to a most frequent pair attaining
   it. Their $b$ difference is then fixed. By (2) their $a$ difference
   has $O(M)$ possibilities. Fix one, merge the proportional groups
   retaining one representative and repeat. At most $g$ merges are
   needed, with total loss at most $(C M^3)^g$ for an absolute $C$.
   Dependence is retested on each new row set.

3. Normalize the representative columns at a common retained row
   and let $X$ be the **largest** retained start. In the resulting
   representation of the approximate starts, every coefficient has
   absolute value at most
   $$
       X\,2^{2gh+O(M^2)} < X\,2^{D/2}.
   $$
   Indeed, take a nonsingular square minor of the representatives.
   Its absolute determinant is at least $2^{-2gh-O(M^2)}$ by (3),
   all its cofactors are at most $2^{O(M^2)}$, and the vector being
   represented has entries of magnitude at most $2X$. Apply Cramer's
   rule. A singleton group would contribute a normalized coefficient
   of magnitude $|\lambda_j|u_{j,\mathrm{anchor}}>2^{D-M}X$ by step 1.
   This is impossible.

Consequently every retained group has at least two members. Undo
normalization, replacing each group by its representative times a
new fixed coefficient. This gives the next approximate representation
with at most $\lfloor g/2\rfloor$ columns. It cannot have zero columns
while the error stays below $1/2$.

## Accounting

Write $F=\ln(C_1 L/r)$ with fixed $C_1$ large enough that $F\ge1$.
Initially $F=O(M\ln M)$. Since $ML/h=O(M^2g L/r)$, one reduction yields
$$
 F_{\rm new}\le (g+1)F+O(g\ln(2M)).
$$
Thus $F+\ln(2M)$ grows by at most a factor $C_2g$ at each step for
an absolute $C_2$. At step $i$ starting from zero we have $g\le M/2^i$.
For any initial sequence of reductions,
$$
 F\le \exp\!\left(\frac{(\ln M)^2}{2\ln 2}+O(\ln M)\right)
    =o(\ln L)
$$
by summing $\ln(C_2M)-i\ln 2$ up through $i=\lfloor\log_2 M\rfloor$
and using $c^2<2\ln 2$. Hence at every stage $r=L^{1-o(1)}>\sqrt L$
for large $L$. The total accumulated error is bounded by
$$
 (1+\log_2 M)M\,2^{M-\sqrt L/(C_0 M)}=o(1).
$$
These estimates apply up to and including any proposed first failure
of the size or error bounds. The reduction therefore leads to a
contradiction.

There are $O(L/m)$ full blocks. Each nonexpensive block costs $O(L)$
since $A\alpha\le B$. The fewer than $L/M^2$ expensive ones cost
$O(mL)$ each. The last incomplete block costs $O(mL)$ and bounded
inputs can be finished in $O(1)$. This proves (1).

The remaining loss is substantial. Even the initial binning in this
proof can have exponentially many records in the number of columns.
The argument does not give a polynomial saving in $L$.
