# Saving a square root of a logarithm by interpolation

For $L=\log_2 n$ this argument gives the uniform bound
$$
             \boxed{\tau(n)=O(L^2/\sqrt{\ln L}).}
$$
The estimate still has exponent $2-o(1)$ in the bit length.
The arithmetic argument below is elementary and independent of
the Subspace Theorem and linear forms in logarithms. The path input
is the sparse expansion in [the decrease construction](../bounds/halving.md#path-input),
from Sections 1–3 of [the historical draft](../initial/Proof.md)
including its finite checks and
[upstream Proposition 1.2](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex).
The interpolation proof is outside Lean.

The basic idea is that a sparse sequence of shifts would leave a
geometric progression very near a coarse integer lattice at most
positions. An integer polynomial supported only at those positions,
with a high order zero at 1, gives a small value when evaluated near
1. To prevent an accidental zero or an extremely small value from
making this observation useless, we control how quickly its successive
derivatives can leave a small neighborhood of zero.

## 1. An interpolation inequality

Let $N$ be a positive integer, $0<\epsilon\le1$, and $H$ a linear
combination of $d=m+e$ real exponentials $e^{u_i x}$, with
$0\le u_1<\cdots<u_d\le N$ and $d\le N+1$.
Suppose $m\ge1$, $e\ge1$, and $H$ vanishes to order at least $m$
at 0. Write $H_j=H^{(j)}(\epsilon)/j!$. Then
$$
 |H_e|\le \exp(O(N))(N/\epsilon)^e\max_{0\le j<e}|H_j|. \tag{1}
$$
The absolute constant is uniform in all parameters and coefficients.

Here are details of the determinant estimate. Use
$\Delta(y)=\prod_{i<j}(y_j-y_i)$. For nonnegative integral exponents
$k_1<\cdots<k_d$, the alternant
$$
 S_{\mathbf k}(y)=\det(y_i^{k_j})/\Delta(y)
$$
is a homogeneous polynomial with nonnegative integer coefficients.
Indeed subtract $y_d^{k_{j+1}-k_j}$ times column $j$ from column
$j+1$, working right to left. Expand along the last row, divide out
the factors $y_d-y_i$ and use the geometric sum identity. This gives
the recursion
$$
 S_{\mathbf k}(y)=\sum_{k_j\le l_j<k_{j+1}}
 y_d^{\sum k_j-\sum l_j-(d-1)}
 S_{\mathbf l}(y_1,\ldots,y_{d-1}),
$$
proving the assertion by induction. In particular each such polynomial
has value at least 1 at the all-ones vector.

The full exponential alternant
$$
 F(y)=\det(\exp(y_i u_j))/\Delta(y)
$$
extends across equal coordinates, is strictly positive and is
coordinatewise nondecreasing for $y_i\ge0$. Indeed expand the
exponentials and apply the determinant product formula (Cauchy–Binet)
to obtain
$$
 F(y)=\sum_{\mathbf k} S_{\mathbf k}(y)
 \det(u_j^{k_i})/\prod_i k_i! .
$$
Every term is nonnegative by the preceding calculation, and the term
$k_i=i-1$ is positive. Expansions of this kind can first be made for
Taylor polynomials and then passed to the limit. On a bounded box
the nonnegative series is bounded by its convergent value at a
strictly increasing positive vector larger in every coordinate.
Translation of every coordinate by $w$ multiplies $F$ by
$\exp(w\sum_i u_i)$.

Use a determinant with first $m$ rows $u_i^j/j!$, $0\le j<m$, and
last $e$ rows $\exp((\epsilon+z_j)u_i)$, $1\le j\le e$. Divide by
$\Delta(z)$ and denote the result by $W(z)$. Coalescing the first
$m$ coordinates of the full exponential alternant at zero gives
$$
 W(z)=\prod_{j=1}^e(\epsilon+z_j)^m\,
 F(0,\ldots,0,\epsilon+z_1,\ldots,\epsilon+z_e). \tag{2}
$$
Equivalently take the coefficient of the monomial with powers
$0,1,\ldots,m-1$ in the first $m$ variables of the undivided
determinant. This also checks the factorials.

Expand in the last $e$ rows at $\epsilon$. We get
$W(z)=\sum_{\mathbf k} C_{\mathbf k} S_{\mathbf k}(z)$, now with
$e$ indices $k_1<\cdots<k_e$. Here $C_{\mathbf k}$ is the determinant
with the same first $m$ rows and last rows
$u_i^{k_j}\exp(\epsilon u_i)/k_j!$. All $C_{\mathbf k}$ are
nonnegative. To check this, expand the last rows in
$u_i^\ell/\ell!$, with coefficients
$\binom{\ell}{k_j}\epsilon^{\ell-k_j}$ (zero when $\ell<k_j$).
Only increasing choices $\ell_1<\cdots<\ell_e$ with $\ell_1\ge m$
contribute in the determinant product formula. Each term is
nonnegative by the alternant calculation and nonnegativity of all
minors of the Pascal matrix with the indicated powers of $\epsilon$.
For the latter, on any finite initial segment the matrix with rows
$\ell$ and columns $k$ is $\exp(\epsilon T)$, where $T_{\ell,\ell-1}
=\ell$ and other entries vanish. It is a limit of products of
nonnegative lower bidiagonal matrices, whose minors are nonnegative
by inspection. This proves the claim.

The coefficient $C_{0,1,\ldots,e-1}=W(0)$ is positive by (2).
Replacing its row of order $j<e$ at $\epsilon$ by order $e$ gives,
up to sign, another coefficient, with $S_{\mathbf k}$ of degree
$e-j$. At $z=(w,\ldots,w)$ for $w=\epsilon/N$, that polynomial is
at least $w^{e-j}$. Also, by (2), monotonicity and translation,
$$
 \frac{W(w,\ldots,w)}{W(0)}
 \le (1+w/\epsilon)^{me}\exp(w\sum_i u_i)
 \le\exp(O(N)).
$$
Thus each row replacement has determinant ratio at most
$\exp(O(N))(N/\epsilon)^e$. Express the row of order $e$ in the
original row basis by Cramer's rule. The first $m$ rows annihilate
the coefficients of $H$ by hypothesis. This proves (1).

## 2. A bound for successive binomial moments

Let $u_1<\cdots<u_d$ now be integers in $[0,N]$, $d=m+e$, and
$f(x)=\sum_i p_i\exp(u_i x)$ vanish to order at least $m$ at 0.
Put
$$
 a_j=f^{(j)}(\epsilon)/j!,\qquad
 b_j=\sum_i p_i\binom{u_i}{j}\exp(u_i\epsilon).
$$
For every $e\le k<d$,
$$
 |b_k|\le \exp(O(N))(N/\epsilon)^e\max_{0\le j<k}|b_j|. \tag{3}
$$
Crucially the exponent on $1/\epsilon$ is only $e$ even when
$k$ is close to $d$.

First prove the same assertion with $a$ in place of $b$. Write
$l=k-e$, $D=d/dx$ and use
$$
 H(x)=\frac1{l!}\prod_{i=1}^l(D-u_i)f(x).
$$
This deletes $l$ frequencies, leaving $d-l=(m-l)+e$ terms, and
decreases the guaranteed order at 0 by at most $l\le m-1$. Apply (1)
with $m-l$ in place of $m$. Each $H_j$ is a combination of
$a_{j+i}$, $0\le i\le l$, with coefficients bounded by
$$
 \binom{l}{i}N^{l-i}\frac{(j+i)!}{l!j!}
 =\binom{j+i}{i}\frac{N^{l-i}}{(l-i)!}\le2^N\exp(N)
$$
for $j\le e$. The coefficient of $a_k$ in $H_e$ is $\binom{k}{e}\ge1$.
This proves the assertion for ordinary derivatives.

Finally $a_j=b_j+\sum_{i<j}c_{ji} b_i$, where
$0\le c_{ji}\le\exp(O(N))$ for $j\le N$. Indeed the coefficient of
$\binom{u}{i}$ in $u^j$ counts surjections from $j$ elements onto
$i$ elements, at most $i^j$, and $i^j/j!\le\exp(i)$.
The triangular relation proves (3). The generalized derivatives used
to prove it need not have integer coefficients.

## 3. Many near-multiples are impossible

Write $X$ for a sufficiently large real number. Suppose
$$
 \tfrac15\ln X\le h=\ln(1/\epsilon)\le 10 X^{1/4},
 \quad
 m=\left\lceil\frac{8X}{h}\right\rceil,\quad
 e=\left\lceil\frac{m}{\sqrt{\ln X}}\right\rceil,\quad N=4m.
$$
Choose an absolute constant $C_0$ sufficiently large and set
$K=\lceil C_0 X/\sqrt{\ln X}\rceil$. For any real
$2^{X/2}\le T\le 2^{2X}$, **fewer than $m+e$ indices**
$u\in\{0,\ldots,N\}$ satisfy
$$
 \operatorname{dist}(T\exp(u\epsilon),\,2^K\mathbb Z)
 \le 2^{X^{3/4}}. \tag{4}
$$

Suppose $d=m+e$ such indices $u_i$ exist. Choose integer coefficients
$p_i$, not all zero, so that
$$
 \sum_i p_i\binom{u_i}{j}=0\quad(0\le j<m),
 \qquad \max_i |p_i|\le 2^{O(m^2/e)}.
$$
For example, take vectors with entries in $[0,B]\cap\mathbb Z$.
There are at most $(1+d B 2^N)^m$ lists of the indicated sums,
less than $(1+B)^d$ for $B=2^{\lceil 10m^2/e\rceil}$ and large $m$.
Subtract two vectors with equal lists. The associated $f$ in Section 2
vanishes to order at least $m$ at 0.

For every $j\le N$, integrality of the weights in $b_j$ gives
$$
 \operatorname{dist}(T b_j,\,2^K\mathbb Z)\le
 E=d\max_i|p_i|\,2^{N+X^{3/4}}.
$$
Here and below
$$
 \log_2 E=O(X/\sqrt{\ln X}),\qquad
 N+e\ln(N/\epsilon)=O(X/\sqrt{\ln X}).
$$
The constants are independent of $C_0$.

In fact $|T b_j|\le E$ for all $j<d$. To begin, for $j<e$,
$\sum_i p_i\binom{u_i}{j}u_i^k=0$ whenever $k<m-j$, since the
polynomial has degree $<m$. Taylor expansion of the exponential gives
$$
 |T b_j|\le
 2^{2X} d\max_i|p_i|\,2^N\exp(N)\epsilon^{m-j}<1
$$
for large $X$, using $(m-e)h\ge4X$. Inductively, (3) gives
$|T b_j|\le\exp(O(N))(N/\epsilon)^e E<2^{K-1}$ for $e\le j<d$,
by choosing $C_0$ sufficiently large. The only possible near-multiple
is zero, proving the assertion.

This is impossible. By the triangular relation in Section 2,
$|a_j|\le\exp(O(N))E/T$ for all $j<d$. Interpolate the polynomial
$$
 P_i(y)=\prod_{l\ne i}(y-u_l)/(u_i-u_l).
$$
Its coefficient of $y^j$, multiplied by $j!$, is bounded in absolute
value by
$$
 \frac{\binom{d-1}{j}N^{d-1-j}j!}{(i-1)!(d-i)!}
 \le2^{d-1}\exp(N)
$$
by distinctness and integrality of the nodes. Applying this polynomial
to the moments recovers
$p_i\exp(u_i\epsilon)=\sum_l p_l\exp(u_l\epsilon)P_i(u_l)$ with
absolute value at most $\exp(O(N))E/T<1$. All $p_i$ would be zero.

## 4. A sparse arithmetic bound

Set $\alpha=\log_2 3$. Let $x$ be a positive integer with
$X=\log_2 x$ sufficiently large. Suppose for a nonnegative integer $B$
$$
 x+\sum_{i=1}^{s} c_i\,2^{b_i}/3^{a_i}
 \equiv 0\pmod{2^B},\qquad
 s\le M,\quad |c_i|\le 2^M,\quad |b_i-\alpha a_i|\le M, \tag{5}
$$
where $c_i$ are integers, $a_i,b_i$ nonnegative integers, and
$X^{1/3}\le M\le X^{2/3}$. Congruences here use odd denominators.
We claim
$$
 B=O(M X/\sqrt{\ln X}). \tag{6}
$$

By pigeonholing the fractional parts of $j\alpha$ for
$0\le j\le\lfloor X^{1/4}\rfloor$, take integers
$1\le t\le X^{1/4}$, $v\ge1$, with
$0<\epsilon=|t\ln 3-v\ln 2|\le 2 X^{-1/4}$.
Nonvanishing follows by unique factorization. Since $3^t$ and $2^v$
are distinct positive integers, $\epsilon\ge1/\max(3^t,2^v)$ by
integration of $1/u$. Thus $h=\ln(1/\epsilon)$ meets the bounds in
Section 3. Take its $m,e,N,K$.

Call an integer $b\in[0,B]$ good when $b+K\le B$ and its distance
from every $b_i$ is greater than $2K$. There are $O(MK)$ other
positions. For every good $b$, set
$E_b=\sum_{b_i<b}c_i 2^{b_i}/3^{a_i}$. Omitting the other terms from
(5) preserves divisibility by $2^{b+K}$. Thus
$$
 3^q(x+E_b)/2^b\in2^K\mathbb Z \tag{7}
$$
whenever the nonnegative integer $q$ satisfies
$|\alpha q-b|\le K$. Indeed the included terms have
$\alpha a_i\le b_i+M<b-K$, so $3^q$ clears their denominators.
Also $|E_b|\le M 2^{2M}$.

If $B$ exceeded a sufficiently large constant times $MK$, we could
choose an integer $b_0\in[0,B-vN]$ with at least half the positions
$b_0+vj$ for $0\le j\le N$ good. In fact $vN=O(X^{5/4})=o(MK)$,
and averaging over $b_0$ gives this conclusion from the bound on bad
positions. Put $q_0=\lceil b_0/\alpha\rceil$, $T_0=x3^{q_0}/2^{b_0}$
and $r=3^t/2^v$. For $b=b_0+vj$ take $q=q_0+tj$. Then
$$
 |\alpha q-b|\le\alpha+N\epsilon/\ln 2=o(K).
$$
At the good positions, (7) proves
$$
 \operatorname{dist}(T_0 r^j,\,2^K\mathbb Z)
 \le 3\exp(N\epsilon) M2^{2M}\le 2^{X^{3/4}}.
$$
If $r>1$, use $T=T_0$ and $u=j$ in (4). If $r<1$, use
$T=T_0 r^N$ and $u=N-j$. In both cases $2^{X/2}\le T\le2^{2X}$,
and at least $(N+1)/2\ge m+e$ positions satisfy (4), a contradiction.
This proves (6).

## 5. Application to total path length

Above a fixed threshold use the fixed-factor decreases of the draft.
There are $O(L)$ in total. Each decrease uses $O(\log_2 x)$ steps
at its own start $x$. Its final ratio is bounded above and uniformly
greater than 1. Group $\lceil\sqrt L\rceil$ decreases at a time.
The [sparse expansion](../bounds/halving.md#path-input) supplies (5)
for a full block, with $x$ the start multiplied by a fixed positive
integer clearing all coefficient denominators, $B$ the total halving
count, and $M=C_1\lceil\sqrt L\rceil$ for an absolute $C_1$. Indeed
multiplying earlier ratios into a term changes $b_i-\alpha a_i$
by $O(\sqrt L)$, and the right side of the exact block identity
is a multiple of $2^B$ in the odd-denominator sense.

If $X=\log_2 x<L^{4/5}$, the direct per-decrease bound already
gives $B=O(M L^{4/5})$. Otherwise $X^{1/3}\le M\le X^{2/3}$
for large $L$ since $X\le L+O(1)$, so (6) gives
$B=O(M L/\sqrt{\ln L})$. Because the product of ratios exceeds 1
the block has at most $B/\alpha$ upward steps. Sum over $O(L/M)$
full blocks, add $O(L^{3/2})$ for the incomplete block and $O(1)$
for bounded inputs. This proves the announced bound on all operations.
