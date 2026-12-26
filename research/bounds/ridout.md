# Avoiding exceptionally close pairs on selected scales

The [variable-degree argument](roth.md) now proves separation at all sufficiently large scales. This file records the earlier, narrower result.

The aim here is an elementary substitute **on an unbounded set of scales**
for one application of the $S$-adic Subspace Theorem in
[the progression argument](../recurrence/progressions.md). We use
the auxiliary-polynomial and multiplicity ideas of
[Roth's original 1955 paper](https://doi.org/10.1112/S0025579300000644).
The distinction between every sufficiently large scale and some
arbitrarily large scales matters in this application.

## A fixed auxiliary space

Consider rational points $x_i$ in the separate coordinates,
each tending to 1 without becoming equal to it. No independence is
required, and the coordinates need not differ from one another.
For fixed $n$ and $\varepsilon>0$ we can choose positive degrees $d_i$
depending only on these two inputs. For **each fixed** nonzero
$P=\sum_v c_v X^v$ of partial degrees at most $d_i$, for all sufficiently
late points, some $j_i\le\varepsilon d_i$ satisfy
$$
     \sum_v c_v \prod_i v_i^{j_i} x_i^{v_i}\ne0 .
$$
This is the [Euler derivative test](../../Bounds/RidoutJets.lean).
It works for any finite collection of polynomials by taking the union
of their exceptional sets. It would not suffice to have a different
unbounded family of auxiliary polynomials at each scale.

To see the test, fix a nonzero coefficient and use coordinate selectors
extracting it. Replace them one by one by Euler derivatives and evaluation,
keeping the result nonzero. After replacing $k$ selectors the next
univariate polynomial is a linear combination of at most
$\prod_{i\le k}(1+d_i)$ fixed polynomials. A nonzero member of such a
family of size $h$ has multiplicity $<h$ away from a common finite
set. Indeed, take a nonzero generator $g$, exclude its roots and apply
$u\mapsto gu'-g'u$ to the family. This kills $g$, and at the specified
points lowers a positive multiplicity by exactly one. Equivalently
use Euler differentiation away from zero. Choose the next degree
larger than $h/\varepsilon$. See [RidoutUni](../../Bounds/RidoutUni.lean)
and [RidoutProject](../../Bounds/RidoutProject.lean).

## The separation statement

Fix positive integers $r,s,W$ and a natural number $C$. Call a scale
$m$ good if for **all** distinct positive integers $X,Y$ with
$\ln\max(X,Y)\le Cm$ and $r^a\mid X$, $s^b\mid Y$ we have
$$
 r^a s^b < e^m X |X-Y|.
$$
[Bounds.Ridout.intervals](../../Bounds/RidoutBands.lean) gives an
integer $D$ such that for every sufficiently large $N$ some integer
$M\in[N,DN]$ has **every** integer in $[M,WM]$ good. The bases
need not be coprime. All three axioms reported are standard logical
ones. This is weaker than the classical eventual separation one would
obtain from the Subspace Theorem. The point is to make the proof
independent of that input.

Write $P=(2C+1)W$, $\varepsilon=1/(16P)$, $n>10/\varepsilon^2$.
Use the degrees above. Suppose for every $i$ we have a bad $m_i$
with $N\le d_i m_i\le WN$. Write $L=PN$ and define
$$
 A_i=d_i a_i\ln r/L,\quad B_i=d_i b_i\ln s/L,\quad
 g_i=d_i(2\ln X_i+m_i)/L-A_i-B_i.
$$
All three lie in $[0,1]$ for large $N$. Indeed
$e^{m_i}|X_i-Y_i|\le Y_i$ gives $Y_i\le 2X_i$ and
$Lg_i/d_i\ge m_i-1$. So
$x_i=Y_i/X_i$ satisfies $0<|x_i-1|\le e^{-Lg_i/d_i}$
and escapes every fixed finite exceptional set.
See [RidoutPoint](../../Bounds/RidoutPoint.lean).

On the integer box $0\le v_i\le d_i$, find a bounded nonzero
integer coefficient array supported on
$$
 \left|\sum_i(v_i/d_i-1/2)A_i\right|\le\varepsilon n,
 \qquad\left|\sum_i(v_i/d_i-1/2)B_i\right|\le\varepsilon n.
$$
Require the Taylor coefficients at $(1,\ldots,1)$ with
$\sum_i(w_i/d_i)g_i\le\frac12\sum_i g_i-\varepsilon n$ to vanish.
Each strip loses at most a tenth of the box by the second moment
under the uniform product measure, and the Taylor conditions
likewise number at most a tenth. Pigeonholing the resulting integer
linear map gives an array of height at most
$2+\prod_i(1+d_i)2^{d_i}$, independent of the weights.
Euler differentiation of order $j$ keeps the Taylor coefficient of
order $h$ zero whenever $w=j+h$ meets the same inequality. This
also holds with indices larger than the degrees by expanding in
the binomial basis. See [RidoutBox](../../Bounds/RidoutBox.lean).

Choose the nonvanishing Euler derivative above. Every surviving
Taylor term has $\sum_i(h_i/d_i)g_i\ge\sum_i g_i/2-2\varepsilon n$.
Thus the logarithm of the absolute value at $x$ is at most
$$
 \ln K+L(2\varepsilon n-\tfrac12\sum_i g_i)
$$
for a fixed $K$ depending only on the box. Clearing
$\prod_i X_i^{d_i}$ gives a nonzero integer divisible by
$r^{\min_v\sum_i a_i(d_i-v_i)}s^{\min_v\sum_i b_i v_i}$
where the minima are over the support. The divisibility holds
term by term, including for bases with common factors.
This gives a lower bound on the same logarithm of
$$
 L(\tfrac12\sum_i(A_i+B_i)-2\varepsilon n)-\sum_i d_i\ln X_i.
$$
Together these imply
$nN\le\sum_i d_i m_i\le 2\ln K+8L\varepsilon n=2\ln K+nN/2$,
impossible for large $N$. Finally replace $N$ by $DN$ for
$D=\prod_i d_i$ to obtain the integer interval starting at
$M=DN/d_i$. [LadderSeparate](../../Bounds/LadderSeparate.lean)
specializes the result to powers of 3 and 2 in the progression proof.
