# The small-budget gain is of square-root order

This note supplies the complementary bound to the
[one-exception construction](one-exception.md). Its probabilistic
input is the ordinary-family estimate stated below and proved in
[the merging argument](merge.md). The scaling to integer trajectories
uses [the typical tradeoff theorem](../speed/tradeoff.md), with that
note's assumptions. All arguments here are outside Lean.

Use $\alpha=\log_2 3$. In the notation of the tradeoff theorem,
$u_0=1/(2-\alpha)$, and for each fixed $\rho>0$ the minimum physical
length under a budget of $\lfloor\rho\log_2 n\rfloor$ exceptions has
typical coefficient $1+(1+\alpha)f(\rho)$ per bit. We prove
$$
 \boxed{\displaystyle
        u_0-f(\rho)\asymp\sqrt{\rho}\quad(\rho\downarrow0),
 \qquad u_0-V(\gamma)\asymp(1+\gamma)^{-1}
        \quad(\gamma\ge0).} \tag{1}
$$
The implied constants are absolute. In particular the improvement
in leading total length is of square-root order for fixed positive
exception rates tending to zero. This is a statement about the
curve of limiting coefficients, with no interchange of the limits
in $n$ and $\rho$.

The main step is a finite estimate. Counting schedules of exceptions
separately loses a square root of a logarithm in the saving. Instead
we split paths recursively at many well-controlled times on a
successful path. Shared initial conditions are handled by the
ordinary-family estimate.

## 1. A family of initial states

Write $x$ for fresh unbiased integer bits, used low bit first, with
as much precision as required. Fix $0\le\omega<1$. At a time
horizon $t$ of positive integral length, measured in halvings, allow
a family $\mathcal A$ of starting states
$$
                  3^a(x+\omega)+Z,\qquad 0\le Z\le D=200. \tag{2}
$$
Here $a$ ranges over nonnegative integers in an interval of length
$\sqrt t$ and $3^a\omega+Z$ must be integral. The family and its
parameters are fixed before sampling $x$. There are at most $D+1$
choices of $Z$ for each $a$. Positive representatives of $x$ suffice.
Only residues modulo $2^t$ matter.

For $e\ge0$ integral, let $W(t,e;\mathcal A)$ be the largest saving
$$
                        t/2-A
$$
among words from any state in $\mathcal A$, ending at their $t$-th
halving, with $A$ upward steps and at most $e$ exceptions in the word.
A segment before one halving with $k$ exceptions has $2k$ upward steps
plus the initial parity bit, since $U$ flips parity. In particular this
is a finite optimization. With no exceptions the trajectories are
ordinary.

We use the following [ordinary-family estimate](merge.md), with
absolute $C\ge1,c>0$, uniformly for the families in (2):
$$
 \Pr(W(t,0;\mathcal A)\ge y\sqrt t)\le C\exp(-c y^2)
 \qquad(y\ge0). \tag{3}
$$
Uniformity in the family is essential, since there can be of order
$\sqrt t$ different initial exponents. The use below is conditional
on previously exposed bits, always leaving fresh bits for $x$.

## 2. Many places to split a successful word

Consider any such word with nonnegative saving, so $A\le t/2$.
Let $j$ count halvings, $p$ the ups used so far, and
$r=j-\alpha p$ the gain in bits. The final gain is at least
$(1-\alpha/2)t>t/5$. A prefix with ratio $R=2^r$ and offset $C'$
sends an initial value $Y$ to $(Y+C')/R$. Each upward step adds the
ratio preceding it divided by 3 to $C'$, and halvings do not change
$C'$.

For $t\ge400$, mark first passages to each even integer gain in
$[t/20,t/10]$. Each such passage is immediately after a halving, at
gain at least the indicated threshold and less than one above it.
There are at least $t/40-1$ marks, all at times
$$
              \eta t\le j\le(1-\eta)t,\qquad \eta=1/20 .
$$
Indeed gain can increase by at most one per halving, both to reach
the mark and from the mark to the end. The sum of $C'/R$ over the
marks is at most $2A/3\le t/3$. Each upward step contributes at most
$1/3$ at the first mark after it, and its contribution then decays
by at least a factor two per mark. This use of many marked times
follows the approach in [the record argument](../speed/proof.md).

Write $x=x_0+2^j x'$ at a mark, with $0\le x_0<2^j$ integral.
The current state from (2) is
$$
      3^{a+p}(x'+\omega')+Z',
      \qquad \omega'=(x_0+\omega)/2^j,\qquad Z'=(Z+C')/R. \tag{4}
$$
Here $Z/R\le D/2$ at each mark. Thus at most $2t/(3D)$ marks
have $Z'>D$. In particular **at least $t/100$ distinct times**
$j$ in the middle range satisfy $0\le Z'\le D$ on this word.
The point of using so many times is that one may test deterministic
cuts without paying a factor of $t$ for choosing one.

## 3. The tail estimate for all exception counts

For absolute constants $A_0>B_0>0$ to be chosen, set
$$
 F(t,e)=\sqrt t\big(A_0\sqrt e-B_0 e^{1/4}\big).
$$
We will prove simultaneously for all families (2) and $y\ge0$
that
$$
 \Pr\big(W(t,e;\mathcal A)\ge F(t,e)+y\sqrt t\big)
       \le C\exp(-c y^2). \tag{5}
$$
The constants $C,c$ are the same as in (3).

First, for any desired absolute $H>0$ we may choose $A_0,B_0$ so that
for $e\ge1$, $e_1+e_2=e$, $t_1+t_2=t$ and $\eta t\le t_i$,
$$
  \Delta=\frac{F(t,e)-F(t_1,e_1)-F(t_2,e_2)}{\sqrt t}
     \ge 1+H e^{1/4}. \tag{6}
$$
Indeed set $r=t_1/t$ and $s=e_1/e$. The left side divided by $e^{1/4}$
is
$$
 A_0 e^{1/4}\big(1-\sqrt{rs}-\sqrt{(1-r)(1-s)}\big)
 + B_0\big(\sqrt r\,s^{1/4}+\sqrt{1-r}\,(1-s)^{1/4}-1\big).
$$
The first bracket is nonnegative by Cauchy–Schwarz and vanishes only
on $r=s$. There the second is $r^{3/4}+(1-r)^{3/4}-1>0$.
Compactness on $[\eta,1-\eta]\times[0,1]$ proves the claim by taking
$B_0$ sufficiently large on a neighborhood of the diagonal, then
$A_0$ sufficiently large off it. Also take $A_0-B_0>10$, so (5) is
automatic for $t<400$ and $e\ge1$.

Induct on $t$, using (3) for $e=0$. Suppose a word witnesses the
event in (5). It has nonnegative saving. For each time $j$ provided
by Section 2 split the word there with $t_1=j$, $t_2=t-j$, and some
allocation $e_1+e_2=e$ of its exception budget. Let $F_i=F(t_i,e_i)$.
Bin the first part's saving $S_1$ using an integer $k$:
$$
              F_1+k\sqrt t\le S_1 < F_1+(k+1)\sqrt t .
$$

Fix $j,e_1,k$. Expose just the low $j$ bits of $x$. The probability
of **any** eligible prefix in this bin is at most
$$
              K C \exp(-c k_+^2/r),\qquad r=j/t, \tag{7}
$$
where $v_+=\max(v,0)$ and $K$ is an absolute constant. This follows
by induction on $t_1$ since the initial exponents can be partitioned
into at most $K$ intervals of length $\sqrt{t_1}$. A negative lower
threshold uses the trivial probability bound.

For the conditional continuation keep every eligible prefix in this
bin for which (4) satisfies $0\le Z'\le D$. All the data in (4)
except $x'$ are determined by the exposed bits and the chosen prefix.
The exponent $a+p$ ranges over an interval of length at most
$2\sqrt t$, since $p=t_1/2-S_1$ and the original $a$ ranged over
length $\sqrt t$. Thus the entire set of possible current states is
covered by at most $K$ families of type (2) for horizon $t_2$, enlarging
$K$ if necessary. The integer part $x'$ is fresh and the fractional
part $\omega'$ is common. This avoids a union over the number of ways
of reaching these states. The second part's saving must exceed
$F_2+(y+\Delta-1-k)\sqrt t$, so by induction its conditional
probability is bounded by
$$
           K C \exp\big(-c (y+\Delta-1-k)_+^2/(1-r)\big). \tag{8}
$$

Multiply (7) and (8), then sum over $k\in\mathbb Z$. For $w\ge0$,
$$
 \frac{k_+^2}{r}+\frac{(w-k)_+^2}{1-r}
             \ge w^2+(k-rw)^2.
$$
On $[0,w]$ this follows by completing the square. Outside, the same
inequality follows by expanding the one nonzero term. The sum of
$\exp(-c(k-rw)^2)$ over all integers $k$ is bounded by an absolute
$C_c$ uniformly in $rw$. With $w=y+\Delta-1\ge y+H e^{1/4}$, the
probability of a successful split at this $j$ with this budget
allocation is therefore at most
$$
              K^2 C^2 C_c \exp(-c y^2-cH^2\sqrt e).
$$
Sum over the $e+1$ allocations. Sum the indicators for all deterministic
cuts $j$ in the middle range and use Markov's inequality with threshold
$t/100$, since Section 2 supplies that many on every successful word.
The loss for choosing $j$ is at most 100. Choosing $H$ large enough
that
$$
      100(e+1)K^2 C^2 C_c\exp(-cH^2\sqrt e)\le C
              \qquad(e\ge1)
$$
proves (5) and closes the induction.

## 4. The limiting curve

In particular (5) applies to the singleton initial state $x$.
Take any fixed policy of the [tradeoff theorem](../speed/tradeoff.md)
with positive mean gain, policy pair $(u,z)$, and $z\le 2\rho$.
Repeat it independently on successive blocks of unbiased bits to
a horizon $t$ divisible by the block size. Independence of the counts
follows by the odd multiplier on unexposed bits. In probability, the
up and exception counts divided by $t$ converge respectively to
$$
            p=\frac{u}{1+\alpha u},\qquad
            \frac{z}{1+\alpha u}\le2\rho .
$$
With probability tending to one the exception count is at most
$\lfloor3\rho t\rfloor$. By (5), with $y=t^{1/4}$ for instance, this
implies $1/2-p\le A_0\sqrt{3\rho}$. For $p\le1/2$ the function
$p\mapsto p/(1-\alpha p)$ has bounded derivative, while larger $p$
already gives $u>u_0$. Thus $u\ge u_0-O(\sqrt\rho)$. Finite policy
pairs approximate any convex combination by concatenation with
repetitions weighted by expected gains. Upward closure and passage
to the limit give $f(\rho)\ge u_0-O(\sqrt\rho)$ for the closed convex
set in [the tradeoff theorem](../speed/tradeoff.md).

Together with [the lower construction](one-exception.md) this proves
the first assertion of (1). Increasing the implied constant if
necessary gives $f(z)\ge u_0-C'\sqrt z$ for all $z\ge0$. Hence
$V(\gamma)\ge\inf_{z\ge0}(u_0-C'\sqrt z+\gamma z)
=u_0-(C')^2/(4\gamma)$ for $\gamma>0$. Together with the lower
construction and the trivial bound for bounded $\gamma$, this proves
the second assertion.
