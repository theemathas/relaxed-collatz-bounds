# Sublinear exception budgets, including arbitrarily slow growth

Write $L$ for an integer, take $2^L\le n<2^{L+1}$ uniformly, and put
$$
 \alpha=\log_2 3,\qquad u_0=1/(2-\alpha),\qquad
 c_0=1+(1+\alpha)u_0=\frac3{2-\alpha}.
$$
Let $\tau_E(n)$ count the minimum physical operations to 1 using at
most $E$ upward operations on even inputs, with value $+\infty$ on
failure. The following upper bound complements the
[lower bound](variable-lower.md).

**Theorem.** There are absolute $c_1,c_2>0$ such that for every sequence
of positive integer budgets $E=E(L)\to\infty$, $E=o(L)$,
$$
 \Pr\left(\tau_E(n)>c_0 L-c_1\sqrt{LE}\right)
       \ll \exp(-c_2 H(E)),\qquad H(E)=\sqrt E.                  \tag{1}
$$
Using the [common-divisor bound](moment.md) also permits
$H(E)=\sqrt{E\ln E/\ln\ln E}$ for large $E$. Together the two
directions show a high-probability gain of order $\sqrt{LE}$ from
the ordinary benchmark. There is no requirement such as
$E\gg\ln L$.

We use the [one-exception policy](one-exception.md) and the
[pair coalescence estimate](merge.md), plus the ordinary trajectory
bounds [timed.md](../audit/timed.md) and
[coupling.md](../audit/coupling.md). The latter two notes detail the
input from Tao's Fourier estimate and the uniform relaxed
[quadratic bound](../../LEAN.md). The argument below is outside Lean.

## 1. Ordinary continuations at a fresh scale

Let $2^{0.8L}\le Y\le 2^{1.1L}$. Fix $\delta>0$. For either choice of
$H$ there is a constant $\gamma>0$ such that, with at most
$O(Y\exp(-\gamma H(E)))$ exceptions, all integers $y\in[Y/2,3Y]$
admit a path to 1 of length at most
$$
                   c_0\log_2 y+\delta\sqrt{LE},                \tag{2}
$$
consisting of an ordinary prefix followed by a relaxed suffix of
at most $E/2$ operations. The constants may depend on $\delta$.
Throughout the proof $E$ tends to infinity with $E/L$ tending to
zero. In particular $H(E)=o(E)$.

Choose $Z=\exp(\epsilon H(E))$ for a sufficiently small absolute
$\epsilon>0$. By the respective uniform relaxed bounds, every
$w\le Z$ has $\tau(w)\le E/2$. For the stronger choice of $H$ this
uses $\ln H(E)\sim\tfrac12\ln E$ and
$\ln\ln H(E)\sim\ln\ln E$. One may enlarge the bound on the finitely
many small inputs, as $E\to\infty$.

* For $H(E)\ge D\ln L$ with a sufficiently large fixed $D$, apply
  (3)–(4) of the [fixed-barrier estimate](../audit/timed.md#a-concentration-estimate-with-a-fixed-lower-barrier)
  in its power case with $z=T=\ln Z$, progression difference 1 and
  a small fixed tolerance parameter. Use two intervals of the form
  $[Y',4Y')$ with $Y'\asymp Y$. The log scale
  $\ell=\ln Y'\asymp L$ satisfies $\ell\le\exp(\eta T)$, and
  $\ell^6 e^{-c T}\ll e^{-c T/2}$ by the choice of $D$.
  Outside this failure proportion an ordinary prefix reaches $Z$
  or below in at most $c_0\log_2 y+O(\sqrt{L H(E)})$ steps.
  The error and the appended $E/2$ steps are $o(\sqrt{LE})$.
* For $H(E)<D\ln L$, apply the policy in
  [coupling.md](../audit/coupling.md#one-policy-for-all-the-estimates)
  with $N=\lceil 3Y\rceil$. Its normal approximation (3) with error
  $O(L^{-1/4})$ and the Gaussian tail show that the length condition
  fails on a proportion $O(e^{-c_\delta E}+L^{-1/4})$ in our interval.
  Indeed $\log_2 y$ there differs from $\log_2 N$ by $O(1)$.
  The selected terminal height $M$ of the ordinary prefix has
  $\Pr(M>Z)\ll Z^{-a}$ for some $a>0$. This follows from the power
  tail proved there on odd dyadic intervals, summing those intervals
  and stripping initial powers of 2. Thus the suffix also meets its
  requirement outside the claimed exceptional set.

Since $L^{-1/4}\le\exp(-H(E)/(4D))$ in the latter range, this proves
the assertion. Furthermore, any such ordinary prefix contains at
least $\lfloor L/5\rfloor$ halvings for large $L$. The full path
needs at least $\log_2 y$ halvings, and the suffix uses $o(L)$ steps.

## 2. Buying an initial saving

Set $s=\sqrt{LE}$. Use $e=\lfloor E/2\rfloor$ successive copies of
the one-exception policy with
$$
 m=\left\lfloor\sqrt{\frac{10^{-3}L}{340e}}\right\rfloor,
 \qquad B=340m^2,\qquad t=eB .
$$
Then $t\sim10^{-3}L$, $m\to\infty$ and $me\asymp s$.
After those blocks take $\lfloor L/5\rfloor$ ordinary shortcuts
(each ending in a halving). Denote the resulting total halving and
up counts by $J=t+\lfloor L/5\rfloor$ and $A$. All decisions in
this construction are determined by the first $J$ low input bits.
Those bits are independent and unbiased. At each block boundary,
given all the bits used up to there, the current input is an odd
multiple of the unrevealed integer part plus a fixed integer.
In particular the remaining digits are again unbiased to their full
remaining precision.

There are absolute $C>c>0$ such that
$$
           cs\le J/2-A\le Cs                               \tag{3}
$$
outside probability $O(\exp(-c' E))$. To see this, let $K$ count
the blocks in which the second trajectory first achieves the
prescribed benefit $m$ by the block deadline. The successes are
independent, each with probability at least $1/2$ by the
one-exception proof. Moreover $A+mK$ has the binomial law with
parameters $J,1/2$. Indeed in a block count primary parity bits
up to the first success, then parity bits of the retained second
trajectory. On failure count primary bits throughout. The success
time is a stopping time in the filtration of exposed bits, and the
trajectory supplying the *next* counted bit is determined before
revealing it. That bit is fair by the odd multiplier. These bits
overcount the actual ups by exactly $m$ per successful block.
The appended ordinary shortcuts continue to give fair bits.
The exponential bound follows from the binomial estimates
$K\ge e/4$ and $|A+mK-J/2|\le me/8$, without requiring independence
between these two statistics.

Write the current state as
$$
                y_*=\frac{3^A n}{2^J}+Z_* .
$$
Then $Z_*\ge0$ and
$$
                         \mathbb E \sqrt{Z_*}=O(1).          \tag{4}
$$
After the first $t$ halvings the analogous offset is at most
$3^{t+2e}$ because there are at most $t+2e$ ups and each halving
reduces the offset. Each appended ordinary shortcut sends the offset
$Z$ to $(3^p Z+p)/2$, where $p$ is a fresh fair bit. Thus the expected
square root contracts by the factor
$r=(1+\sqrt3)/(2\sqrt2)<0.97$ up to a bounded additive term.
Since $r^{\lfloor L/5\rfloor}3^{(t+2e)/2}=o(1)$, iteration gives (4).

## 3. Comparison inputs and physical time

For every integer $a$ satisfying
$$
                    cs/2\le J/2-a\le 2Cs
$$
put $r_a=J-\alpha a$ and $Y_a=2^{L-r_a}$. Then $r_a/L$ tends
uniformly to $0.201(1-\alpha/2)$, so $0.01L<r_a<0.1L$ for large $L$.
For any fixed integer $0\le l\le\exp(H(E))+2$, the input
$$
                    y_{a,l}=\left\lfloor 3^a n/2^J\right\rfloor+l
$$
lies in $[Y_a/2,3Y_a]$ with each atom of mass at most $2/Y_a$,
by counting preimages of an interval of length $2^{r_a}$. Hence
for each fixed pair $a,l$ condition (2) and its ordinary prefix
requirement hold outside probability $O(\exp(-\gamma H(E)))$.

We will ensure that some such comparison input has this good path
and, within $h=\lfloor L/5\rfloor$ ordinary shortcuts starting at
$y_*$ and $y_{a,l}$ respectively, the two states merge with equal
**cumulative** up counts, including $A$ and $a$ respectively.
Equality at the start is allowed. Following the ordinary path from
$y_*$ until merger and taking the comparison path thereafter costs
at most
$$
 \begin{aligned}
 J+a+c_0\log_2 y_{a,l}+\delta s
   &= c_0 L+J+a-c_0 r_a+\delta s+O(1)\\
   &= c_0 L-(1+\alpha c_0)(J/2-a)+\delta s+O(1).
 \end{aligned}                                                \tag{5}
$$
In fact, if $j$ shortcuts were used up to merger, the actual prefix
has total time $J+a$ plus the cost of the comparison path through
$j$ shortcuts. The remaining cost is identical. No exceptions have
been added between the first $e$ blocks and the final suffix, so the
budget holds. Choose $\delta<(1+\alpha c_0)c/4$, then take $\gamma$
from Section 1 with this choice. Equation (5) gives the desired
saving.

## 4. How many comparison inputs need testing?

Choose a large fixed $D'>10/\gamma$, and
$0<\kappa<\min(\gamma/4,1/(8D'),1)$.

If $H(E)\ge D'\ln L$, test all the exponents from Section 3 and
all $0\le l\le\lceil\exp(\kappa H(E))\rceil+1$. There are at most
$O(L\exp(\kappa H(E)))$ pairs, so the union of failures still has
probability $O(\exp(-\gamma H(E)/2))$. Outside another exceptional
set of probability $O(\exp(-\kappa H(E)/2))$, (4) gives
$Z_*\le\exp(\kappa H(E))$. On (3) the pair $a=A$,
$l=y_*-\lfloor 3^A n/2^J\rfloor$ is then on the list and merges
immediately.

If $H(E)<D'\ln L$, test just $l=0$ on a grid of exponents of spacing
$$
                   M=\lfloor\sqrt L\exp(-\kappa H(E))\rfloor .
$$
Here $M\ge\tfrac12 L^{3/8}$. Take all multiples of $M$ in the
interval of Section 3. Their number is
$O(1+\sqrt E\exp(\kappa H(E)))$, so the union of the exceptional
sets for (2) has probability $O(\exp(-\gamma H(E)/2))$. On (3)
the largest multiple $a\le A$ belongs to the grid for large $L$,
since $M=o(s)$.

To compare that choice with the actual state, condition only on the
low $J$ bits of $n$, with no conditioning on the comparison paths.
Put $n/2^J=U+q$ with $U$ integral and $0\le q<1$. The next $h$ bits
of $U$ are independent fair bits, because $J+h<L$. We have the pair
$$
                3^A(U+q)+Z_*,\qquad
                3^a(U+q)-\{3^a q\}
$$
where braces denote fractional part. The exponents and offsets are
fixed under the conditioning. By (1) of [merge.md](merge.md), the
conditional probability that merger with equal cumulative counts
fails through $h$ is
$$
                    O((1+M+Z_*^{1/4})/\sqrt L).
$$
Averaging with (4) gives $O(\exp(-\kappa H(E)))$ for this failure
on (3). Combining the bounds proves (1).

The comparison relies on two different probability estimates.
The ordinary continuation is tested for each fixed comparison input
over the original dyadic interval. Merger is tested conditionally on
the prefix bits for just the comparison selected by that prefix.
No uniformity of the actual current state $y_*$ on a shorter dyadic
interval is assumed.
