# An elementary proof by elimination at distinct scales

This is a guide to the compiled proof of `Bounds.tau_subquadratic`.
It needs neither the Subspace Theorem nor determinant estimates. Its rate
is much weaker than [the sampling estimate](../recurrence/ladder.md).
Its utility is the general statement about exceptional bit lengths, even
when signs, coefficients and the chosen paths vary from row to row.

## Arithmetic statement

Fix positive integers $J,K$. For bit lengths $0\le r<L$ suppose we have
chosen one row of integers $z_r,c_{rt},i_{rt},j_{rt}$, $1\le t\le J$,
with
$$
 2^r\le |z_r|\le 2^{r+K},\quad |c_{rt}|\le 2^K,\quad
 0\le i_{rt},j_{rt}\le KL,\quad
 2^{-K}\le 2^{j_{rt}}/3^{i_{rt}}\le 2^K .
$$
Let $U_{rt}=c_{rt}2^{j_{rt}}/3^{i_{rt}}$. Suppose one rational vector
$\lambda$ satisfies
$$
    3^A(z_r-\sum_t\lambda_t U_{rt})\in 2^{4L}\mathbb Z
$$
on these rows with $A=KL$. The number of rows is $o(L)$ uniformly
in $\lambda$. The underlying elimination lemma permits arbitrary $A\ge0$. The only restriction on the labels is **one row per
bit length**. In particular a count of possible starting integers at
one bit length does not follow from this theorem.
[RowCount.lean](../../Bounds/RowCount.lean) gives the threshold as a
function of $J,K$ and the desired reciprocal density.

## Proof

Partition the exponents in each column into bins of width
$w=\lceil cL\rceil$ in both coordinates. Here $c>0$ is fixed before
taking $L$ large. The number of cells is bounded independently of $L$.
On a cell factor $2^{\min j}/3^{\max i}$ out of each column
(one can also use the corresponding bin endpoints). The new entries are
integers of absolute value at most $2^{4w}$ when $w\ge K$.

**Shortening lemma.** Suppose $|z_r|\le 2^X$ on the cell,
$w\ge\max(1,J,K)$ and $X+C_J w<4L$. Then $z$ is an *exact*
linear combination of the original columns on the cell with coefficient
magnitudes at most $2^{X+C_Jw}$. This also holds when starting with
an exact combination of a subset of columns, keeping that subset and
using arbitrary precision. The constant in
[Narrow.lean](../../Bounds/Narrow.lean) is $C_J=4\ell_J+4$,
$\ell_0=0$, $\ell_{j+1}=3\ell_j+5$.

For the proof use a nonzero integer pivot and replace each row by
the pivot times that row minus its entry times the pivot row. In a
zero column just set the corresponding coefficient to zero. At each
stage the same divisibility holds, and each cross product increases
log heights by at most the sum of the two log bounds plus one. At
the end each residual is an integer of magnitude strictly below
$2^{4L}$ divisible by $2^{4L}$, since three is odd. Back substitution
divides by integers of magnitude at least one. Restoring the original
column scales costs only $O(w)$ bits. See
[Eliminate.lean](../../Bounds/Eliminate.lean) for the induction including
the height bounds. This proof allows arbitrary dependencies among columns.

With $X=L+K$ and $c$ sufficiently small, we are reduced to bounding
the number of rows of an exact combination. Use induction on the number
of available columns. With none, no row is possible. Otherwise take the
largest label $r_0$ as an anchor. For any fixed tolerance $1/D$ discard
the rows with $r_0-r<(C_J+5)w$, choosing a new small $c$ so these cost
at most $L/(2D)$. Partition what remains into cells at this width.
On each nonempty cell shorten with $X$ the largest remaining label plus
$K$. The shortened combination **cannot** work at the anchor. Indeed
even summing $J$ coefficients times entries of size at most $2^{2K}$
gives less than $2^{r_0}$. Thus it differs from the old combination.
Interpolate the two vectors over the rationals to make a differing
coordinate zero, preserving all equations in the cell.
[ReduceRows.lean](../../Bounds/ReduceRows.lean) implements this operation.
Apply induction to each cell with reciprocal tolerance $2D$ times
the number of possible cells. This proves the count with no dependence
on either the anchor or the original coefficients.

## Counted paths

Use [the sparse profiles](sparse-lean.md) for each fixed $m>0$.
Each block either finishes or loses at least $m$ bits of starting
length. The cost is at most $K'(L+1)$ for a constant depending only on
$m$. For a nonterminal block with at least $4L$ halvings the sparse
equation gives the congruence above, after clearing its bounded
denominator. [Exceptional.lean](../../Bounds/Exceptional.lean) chooses
one witness at each possible label, independently of the trajectory.
Only $o(L)$ labels are possible and no label can recur. All other
nonterminal blocks cost at most $8L$ each, since they have at most
as many ups as halvings. There are at most $L/m$ of them, taking
$L$ one more than the initial floor logarithm. First choose $m$ large,
then $L$. The counted statement and the explicit estimate are in
[Subquadratic.lean](../../Bounds/Subquadratic.lean).

The arithmetic proof and the implication from sparse blocks to counted
paths use only the standard logical axioms. Instantiating the block
hypotheses uses the same native finite checks as the quadratic theorem.
See [Audit.lean](../../Audit.lean).
