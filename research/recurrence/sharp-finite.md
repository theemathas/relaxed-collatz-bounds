# Sharp sparse-exception gain on unbiased bits

Let $W(t,e;\mathcal A)$ have the meaning of
[the aggregation proof](aggregation.md#1-a-family-of-initial-states):
the largest saving $t/2-A$ in upward count through $t$ halvings,
over at most $e$ exceptions and a family $\mathcal A$ of initial states
$$
           3^a(x+\omega)+Z,\qquad 0\le Z\le D,
$$
integral with common $\omega\in[0,1)$ and fresh unbiased integer
bits $x$. Exponents are nonnegative integers spanning length at most
$\sqrt t$. Take $D\ge200$ fixed, and write $W(t,e)$ for a singleton
start $x$. The $A$ in the saving counts only **subsequent** up
operations, excluding the initial exponent.

**Theorem.** For each $\epsilon>0$, there are constants
$C,c>0$ and $K_\epsilon$ such that uniformly for all $t,e,\mathcal A$,
$t\ge1$, $e\ge0$ integral, and $y\ge0$,
$$
 \Pr\left(W(t,e;\mathcal A)\ge
        (1+\epsilon)\sqrt{te}+K_\epsilon e+y\sqrt t\right)
                 \le C\exp(-c y^2).                           \tag{1}
$$
The constants can depend on $D$. For $e\to\infty$, $e=o(t)$,
$$
 \frac{\mathbb E W(t,e)}{\sqrt{te}}\longrightarrow1,\qquad
 \Pr\left(\left|\frac{W(t,e)}{\sqrt{te}}-1\right|>\epsilon\right)
                        \ll_\epsilon\exp(-c_\epsilon e).       \tag{2}
$$
These are estimates in a finite probability space. In particular they
make no assumptions about later dynamics from an individual integer.
They use the [fixed-budget limit](frontier.md), the
[Brownian estimates](brownian.md), and the recursion of the
[aggregation proof](aggregation.md). The only result from random
matrix theory needed here is cited in the Brownian note.

## 1. A uniform starting estimate for any finite list of budgets

There exist $C,c>0$ independent of any budget cutoff such that
for every fixed integer $e_0$, some $K$ makes
$$
 \Pr(W(t,e;\mathcal A)\ge\sqrt{te}+Ke+y\sqrt t)\le C e^{-c y^2}
                         \qquad(0\le e\le e_0).                \tag{3}
$$
Indeed write $P_e(t)$ as in [frontier.md](frontier.md), including
the initial exponents in the optimization. Then
$W(t,e;\mathcal A)\le P_e(t)+\sqrt t$. For each fixed $e$,
$2P_e(t)/\sqrt t$ converges in law to the Brownian last-passage
value on $e+1$ lines, uniformly in the sense of convergence along
every sequence of families. By the [Brownian tail bound](brownian.md),
at each fixed $y\ge3$,
$$
 \limsup_{t\to\infty}\sup_{\mathcal A}
 \Pr(W(t,e;\mathcal A)\ge\sqrt{te}+y\sqrt t)
                   \le \exp(-2(y-2)^2).
$$
This uses the closed-set upper bound for convergence in law and
$\sqrt{e+1}\le\sqrt e+1$. The right side is independent of $e$.

For $y$ larger than $2A_0\sqrt{e_0}+4$ one already has a uniform
Gaussian estimate by [aggregation, (5)](aggregation.md#3-the-tail-estimate-for-all-exception-counts),
using its fixed leading constant $A_0$. For the remaining $y$ take
integer parts in the preceding limit bound, enlarge $C$ and reduce
$c$ by absolute factors. Only finitely many integers and $e\le e_0$
are involved, so the resulting bound holds for all sufficiently large
$t$ depending on $e_0$. At smaller $t$ use $W\le t/2$ and enlarge
$K$ for $e\ge1$. For $e=0$ use the ordinary-family bound directly.
This proves (3).

## 2. Closing the recursion with leading constant arbitrarily near 1

We can assume $\epsilon$ sufficiently small. Choose $e_0$ large,
to be specified, and take $K$ from (3). Put
$$
 B=\tfrac12\epsilon e_0^{1/4},\quad
 q(e)=(1+\epsilon)\sqrt e-\min(\epsilon\sqrt e,B e^{1/4}),
 \qquad F(t,e)=\sqrt t\,q(e)+Ke .
$$
In particular $q(e)\ge\sqrt e$. We prove the tail bound (1) with
$F(t,e)$ replacing $(1+\epsilon)\sqrt{te}+K e$.

Recall the recursion in [aggregation, §3](aggregation.md#3-the-tail-estimate-for-all-exception-counts).
For given $C,c$ from (3) it only requires the following slack condition,
for some sufficiently large fixed $H$ independent of $e_0$:
$$
 \frac{F(t,e)-F(t_1,e_1)-F(t_2,e_2)}{\sqrt t}
                     \ge 1+H e^{1/4}                          \tag{4}
$$
whenever $e>e_0$, $e_1+e_2=e$, $t_1+t_2=t$ and $t_i\ge t/20$.
Indeed a word meeting the threshold has nonnegative saving and
hence at least $t/100$ eligible cuts for $t\ge400$. At each cut one
bins the first saving in units of $\sqrt t$ relative to $F(t_1,e_1)$.
Inductively bounding the two tails as there and summing the Gaussian
convolution uses (4) and costs at most
$C'\exp(-c y^2-cH^2\sqrt e)$ per budget allocation. The fixed $C'$
does not involve the centers $F$. The factor $100(e+1)$ for cuts and
allocations is absorbed by the slack as there. The base cases are
(3) for $e\le e_0$ and the trivial $W\le t/2$ for $t<400$ after
increasing $K$ if necessary.

To check (4), set $r=t_1/t$, $s=e_1/e$,
$g(s)=\min(2\sqrt s,s^{1/4})$. The linear $Ke$ cancels. Since
$e>e_0$, the left side is at least
$$
 (1+\epsilon)\sqrt e
       \big(1-\sqrt{rs}-\sqrt{(1-r)(1-s)}\big)
   + B e^{1/4}
       \big(\sqrt r\,g(s)+\sqrt{1-r}\,g(1-s)-1\big).
$$
The first bracket is nonnegative, vanishing only at $r=s$. On that
diagonal the second is strictly positive since
$\sqrt r\,g(r)=\min(2r,r^{3/4})>r$ when $0<r<1$. On the compact
domain $1/20\le r\le19/20$, $0\le s\le1$, use a fixed neighborhood
of the diagonal where the second bracket stays uniformly positive.
Outside it the first is bounded below by a positive constant, and
the second is at least $-1$. Since $B e^{1/4}\le\epsilon\sqrt e/2$,
taking $\epsilon$ sufficiently small and then $e_0$ sufficiently large
proves (4) everywhere. This proves (1).

## 3. Attainment by independent blocks

For any small fixed $\epsilon>0$, choose a sufficiently large fixed
integer $k$. For all sufficiently large $m$ the fixed-budget limit
and the Brownian lower bound on its mean give
$$
               \mathbb E W(m,k)\ge(1-\epsilon)\sqrt{mk}.
$$
Use the minimizing word with a fixed tie-breaking rule. Its upper
tail in units of $\sqrt m$ is uniformly Gaussian after a fixed shift
depending on $k$ by aggregation. Its lower tail is controlled by
ordinary fair bits. Thus the centered saving divided by $\sqrt m$
has both exponential moments at parameter $s$ bounded by
$\exp(C_k s^2)$ near zero, by Taylor expansion and the tail bounds.

Take $l=\lfloor e/k\rfloor$ blocks, with lengths differing by at
most one and summing to $t$. Each has budget $k$. All their lengths
are asymptotic to $t/l\to\infty$. The block savings are independent
by the odd multiplier on fresh bits, and the expectation of their
sum is at least $(1-2\epsilon)\sqrt{te}$ for large $t$.
The preceding exponential moments and exponential Markov inequality
give probability $O_\epsilon(\exp(-c_\epsilon e))$ of a shortfall by
$\epsilon\sqrt{te}$ or more. Explicitly use a small constant multiple
of $\sqrt{e/t}$ as the parameter for the unscaled sum, so the scaled
parameters are bounded by a small constant times $\sqrt k$.
The upper deviations in (2) follow from (1) since $e=o(t)$.
Integrating (1) and using the block expectations proves the assertion
about the mean as well.

## 4. The exact small-budget coefficient

Use the [tradeoff theorem](../speed/tradeoff.md), with its dependencies
for interpreting the curve on actual integer inputs. Put
$\alpha=\log_2 3$, $\beta=1-\alpha/2$, $u_0=1/(2-\alpha)$.
We obtain
$$
 \boxed{\displaystyle
       u_0-f(\rho)\sim\beta^{-3/2}\sqrt\rho\quad(\rho\downarrow0),
       \qquad u_0-V(\gamma)\sim \frac1{4\beta^3\gamma}
                           \quad(\gamma\to\infty).}             \tag{5}
$$

For a finite policy through $t$ halvings of positive mean gain, let
$p,q$ be its expected up and exception counts divided by $t$, and
put $s=1/2-p$. Then its pair $(u,z)$ satisfies
$$
 z=\frac q{\beta+\alpha s},\qquad
 u_0-u=\frac{s}{\beta(\beta+\alpha s)} .
$$
Repeating independently to arbitrarily large lengths shows
$s\le(1+\epsilon)\sqrt q+K_\epsilon q$ by (1). Indeed apply (1)
with a budget per halving just above $q$, use the law of large numbers
for both counts, and let the budget decrease to $q$. For $s\ge0$ this
gives
$$
 u_0-u\le(1+\epsilon)\beta^{-3/2}\sqrt z+(K_\epsilon/\beta)z.
$$
For $s<0$ this is automatic. The inequality passes to the closed
upward convex hull by concavity of the right side and monotonicity.

In the other direction use $k$ as in Section 3 and a block of
$m=\lceil k/(\beta\rho)\rceil$ halvings with budget $k$. Then
$s\ge(1-\epsilon)\sqrt{k/m}$, $z\le\rho$ and $s\to0$ as $\rho\to0$
by the upper estimate. This gives the matching bound for $f$ after
letting $\epsilon$ decrease to zero. Finally
$$
 u_0-V(\gamma)=\sup_{z\ge0}(u_0-f(z)-\gamma z).
$$
For large $\gamma$ the supremum can be restricted to $z\le u_0/\gamma$.
Maximizing $c\sqrt z-\gamma z$ gives $c^2/(4\gamma)$, proving the
second assertion of (5).
