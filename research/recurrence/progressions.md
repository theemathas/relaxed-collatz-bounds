# Conditional speeds in sparse arithmetic progressions

Here $\alpha=\log_2 3$, and
$$
 c=c_*\ln2=\frac{1+\mu}{1-\alpha\mu}
$$
is the typical number of operations per input bit from the
[limiting speed theorem](../speed/proof.md).
Write $A_b(x)$ for the fewest ups through exactly $b$ halvings,
with arbitrary endpoint. This depends only on $x\bmod 2^b$, so we
can write $A_b(d)$ for any integer representative $d$.

## Result

Fix a finite set of primes $S$ containing 2 and 3, and a
$\delta\in(0,1)$. Let $M,H$ be positive integers and put
$$
 B=v_2(M),\qquad L=\log_2(MH).
$$
Suppose $H\ge 2^{\delta L}$ and the part of $M$ supported on primes
outside $S$ is at most $H^{1-\delta}$. For instance $M$ can be any
power of 2 or 3 in the indicated size range. Choose any $0\le d<M$
and take $n=M y+d$ for a uniform integer $H\le y<2H$.

**Theorem.** Uniformly in all these choices as $L\to\infty$,
$$
 \boxed{\displaystyle
   \tau(n)=B+A_B(d)+c\,(L-B+\alpha A_B(d))+o_P(L).}              \tag{1}
$$
For a fixed tolerance $\epsilon L$, the lower and upper failure
probabilities are $O(e^{-c_1 L})$ and $O(e^{-c_2\sqrt L})$,
respectively, with constants allowed to depend on $S,\delta,\epsilon$.
In particular the typical speed is unchanged on the progression if
$M$ is odd. For even $M$ the change in typical cost has an explicit
finite formula in terms of the prescribed binary suffix, to first
order. The theorem is uniform over progressions, with the exceptional
fraction measured separately on each progression.

**Worst-case corollary.**
$$
 \boxed{\displaystyle
 \limsup_{n\to\infty}\frac{\tau(n)}{\ln n}
   \ \ge\ c_*+\frac1{\ln2}+\frac1{\ln3}>6.75 .}                \tag{2}
$$
Indeed choose $M=2^B$, $d=M-1$. Every path through $B$ halvings
works also at the signed input $-1$. Its signed endpoint is at most
$-1$, forcing its ratio $R=2^B/3^a\le1$ by the nonnegative offset.
Thus $A_B(d)\ge B/\alpha$. Take $H=2^{\lceil\eta B\rceil}$ with
fixed $\eta>0$ and use (1). Let $B$ grow and then $\eta$ decrease to
zero, noting $\log_2 n=L+O(1)$. The numerical inequality uses
$c_*>4.4$. In particular the worst-case excess over the typical
speed is strictly positive. More quantitatively, for any
$\theta\in(0,1)$, taking $M=2^{\lfloor\theta l\rfloor}$,
$H=2^l/M$, $d=M-1$, gives at least
$(1-o(1))2^{l-\lfloor\theta l\rfloor}$ integers in $[2^l,2^{l+1})$
with
$$
 \frac{\tau(n)}{\ln n}
 \ \ge\ c_*+\theta(1/\ln2+1/\ln3)-o(1).
$$

The proof uses the two tail bounds for $A_b$ in the speed theorem,
the ratio comparison in [envelope.md](envelope.md) and the quadratic
total bound. We give details of the additional arithmetic input
because one cannot assume that the intermediate states are uniform
on low bits from the original $y$. The proof uses the $S$-adic
Subspace Theorem in dimension two with fixed exponents and gives
no effective starting size. It is outside Lean.

## A uniform residue test

Set $\xi=\delta^2/10$. Fix a large absolute constant $C$. Consider
any deterministic up and halving counts $0\le a,b\le C L$, $b\ge B$.
Set $r=b-\alpha a$. Take any positive integer $h$ with
$$
                     h\le\xi L,\qquad r+h\le L.
$$
Then for any residue $j\bmod 2^h$ we have
$$
 \Pr\!\left(\lfloor 3^a n/2^b\rfloor\equiv j\bmod 2^h\right)
                             \ll 2^{-h}.                       \tag{3}
$$
The bound holds for all sufficiently large $L$ in terms of $S,\delta,C$.

Indeed put $P=M/2^B$, $t=b-B$ and $\lambda=3^a P/2^t=M2^{-r}$.
The expression before rounding is $\lambda y+\nu$ for fixed $\nu$.
If $\lambda\le1$, its range has length at most $\lambda H$ and
$\lambda H=2^{L-r}\ge2^h$. Each integer part occurs at most
$2/\lambda$ times, proving (3). For $\lambda>1$ and $t+h\le\log_2 H$,
the map on complete periods of $y\bmod 2^{t+h}$ gives uniform residues
after rounding, by oddness of $3^aP$. Incomplete periods cost a factor
at most two.

It remains to treat $\lambda>1$ and $2^{t+h}>H$. Put
$Q=\lfloor H^{1-\delta/4}\rfloor$. By the pigeonhole principle,
there are coprime $p,q$ with $1\le q\le Q$ and
$$
             |q\lambda/2^h-p|\le 1/Q.
$$
We claim $q>H^{\delta/4}$. Otherwise form the integers
$$
                   X=q3^aP,\qquad Y=p2^{t+h}.
$$
Then $|X-Y|/X\le 2^h/Q=o(1)$ and $X\le 2^{O_C(L)}$. In particular
$p>0$ for large $L$. The product of the two coordinate absolute
values at each prime of $S$, combined with the forms $X,X-Y$ at
infinity, satisfies
$$
 |X|\,|X-Y|\prod_{p'\in S}|X|_{p'}|Y|_{p'}
             \le q H^{1-\delta}/Q\ll H^{-\delta/2}.
$$
This uses that $3\in S$ and $P$ has at most the indicated part
outside $S$, and that $2^{t+h}$ divides $Y$.

By [Schlickewei's theorem as stated in Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4),
the integer vectors hence lie in finitely many proper rational
subspaces. Indeed at each place the forms are independent, fixed
and rational, and the bound on the product is below
$\max(X,Y)^{-\eta}$ for some fixed $\eta>0$ for large $L$.
But $Y/X\to1$ uniformly, so the only possible line for large $L$ is
$X=Y$. This is impossible by $q<2^{t+h}$ and oddness of $3^aP$.

Thus $q>H^{\delta/4}>2^h$. Divide the interval of $y$ into blocks
of length $q$ with a possible final shorter block. On each block
the fractional parts of $(\lambda y+\nu)/2^h$ are within $1/Q$ on
the circle of distinct points of a translated $1/q$-grid, by applying
the approximation to the increments from the start of the block.
The event in (3) is a circle interval of length $2^{-h}$, hitting
$O(q/2^h+1)$ such points even after enlargement. This proves (3).

## Starting the transfer after the forced bits

Write $A=A_B(d)$ and $r_0=B-\alpha A$. Let $r_*$ be the **largest**
gain attainable with at most $B$ halvings. By
[the comparison (3)](envelope.md#2-a-maximizing-path-need-not-have-a-very-small-ratio)
between an exact-$B$ path and the largest ratio,
$$
          -C_0\le r_0\le r_*\le r_0+C_0
$$
for an absolute $C_0$, since $r_*\ge0$. The quantities depend only on
$d\bmod 2^B$. In particular $L-r_0\ge L-B\ge\delta L$.

For any path, at counts $(a,b)$ with gain $r$ the state is
$$
   x=3^a n/2^b+Z,\qquad
   Z=\tfrac13\sum_{\text{earlier up steps}}2^{r'-r},
$$
where $r'$ is the gain just before the up step. If all previous
gains are $\le r+C_0$ and $a\le C L$, the integer $x$ therefore
differs from $\lfloor 3^a n/2^b\rfloor$ by an integer between 0
and $O_C(L)$. We call such a position eligible when also
$b\ge B$, $b\le C L$. This includes record gains after $B$ and
the end of a path realizing $A$ under the indicated count limits.

Fix $0<p_-<\mu<p_+<1/\alpha$. By
[(2) and (9) of the speed proof](../speed/proof.md), the fraction
of residues $x\bmod 2^h$ violating
$$
             p_-h\le A_h(x)\le p_+h                           \tag{4}
$$
is $O(e^{-c_3 h})$. We can take $p_+$ bounded away from $1/\alpha$
since $\mu\le1/2$. By (3) and a union bound over counts, shifts and
horizons, except for probability $O_C(L^4 e^{-c_3 h_0})$, (4)
holds **simultaneously** at every eligible position on every path
and for every integer $h_0\le h\le\xi L$ with $r+h\le L$.
This use of deterministic tests requires no conditional distribution
given that the path actually visits the tested state.

## Lower bound in (1)

Consider any path reaching 1, so the final gain is at least
$\log_2 n\ge L$ by nonnegativity of the offset. It suffices to treat
paths of length at most $C L$ for $C$ sufficiently large.
Take the first passage to gain $\ge r_*+1$. It occurs strictly after
the $B$th halving, since the gain increases only by halving and no
earlier gain can exceed $r_*$. Its gain is $\le r_0+C_0+2$.
The length so far is at least $B+A$.

Choose $h=\lfloor\lambda_0 L\rfloor$ for a sufficiently small fixed
$\lambda_0<\xi$, also much smaller than $\delta$. From this record,
while the current gain $r$ satisfies $r+h\le L$, mark the first
subsequent passage to $r+g$, where
$$
                    g=(1-\alpha p_-)h .
$$
Each such segment has gain in $[g,g+1]$ and uses at least $h$
halvings on the simultaneous good event with $h_0=\lceil g\rceil$.
In fact if it used $j<h$ halvings then $j\ge g$ and (4) applied
to horizon $j$ at its starting mark bounds its gain by
$(1-\alpha p_-)j<g$. The segment length is consequently at least
$$
               h+(h-g-1)/\alpha=(1+p_-)h-1/\alpha .
$$
There are at least $(L-h-r_0-C_0-2)/(g+1)$ segments. Taking $p_-$
close enough to $\mu$, then $\lambda_0$ small, then $L$ large gives
the desired length lower bound with any prescribed tolerance.
The failure probability is exponentially small in $L$.

## Upper bound in (1)

Use $h=h_0=\lfloor\lambda_0\sqrt L\rfloor$ with a small fixed
$\lambda_0>0$. Start by realizing $A$ through $B$ halvings.
Repeat while $r+h\le L$. By (4) a word using $h$ halvings
and at most $p_+h$ ups exists at the current eligible position.
Use just its prefix to the first passage to $r+(1-\alpha p_+)h$.
This makes the next position eligible, since its gain exceeds all
intervening gains and is greater than the initial $r_0$.
There are at most
$$
                   \frac{L-r_0}{(1-\alpha p_+)h}+1
$$
such segments, each of length at most $(1+p_+)h$. These deterministic
bounds ensure all counts are below $C L$ by choosing $C$ large enough
at the start. The simultaneous good event fails with probability
$O(e^{-c_2\sqrt L})$.

At the last position the state is at most $3\cdot 2^h+O_C(L)$.
By the [quadratic bound](../../LEAN.md) we can finish in $O(h^2)$
operations with absolute implied constant for large $L$.
Take $p_+$ sufficiently near $\mu$, then $\lambda_0$ small in
terms of the tolerance, then $L$ large. The combined length satisfies
the asserted upper bound.

## Scope

The proof specifies the effect of any prescribed binary suffix on
typical lifts by a positive proportion of extra bits, including
suffixes with near-maximal $A_B$. It gives no such estimate for
the single lift $y=1$. In particular (2) is a one-sided bound.
A large-deviation bound uniform over individual inputs would require
an argument beyond (3).

