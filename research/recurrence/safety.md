# A decreasing integer test and an extremal growth problem

This note gives equivalent forms of the uniform logarithmic question.
None is a proof of that bound. The equivalences with **additive $O(1)$
errors** use [the offset theorem](offset.md) and its dependencies.
The explicit test and the identity in Section 1 are elementary.

Write $\alpha=\log_2 3$, $L=\log_2 n$. Each $U$ and each legal $D$
costs one step.

## 1. A recurrence in two decreasing parameters

For an integer $J$ and a nonnegative integer $q$, define the Boolean
predicate $F(q,J)$ by
$$
\begin{aligned}
 F(0,J)&\ \Longleftrightarrow\ J>0,\\
 F(q,J)&\ \Longleftrightarrow\ J>0
 \ \text{and}\ \bigwedge_{0\le e\le v_2(J)}
 F(q-1,J/2^e-3^{q-1}) \quad(q>0).
\end{aligned}
$$
For $J\le0$ return false without evaluating $v_2$. Both coordinates
strictly decrease at each recursive call.

This predicate describes a set $S$ of **positive** rationals with
denominator a power of 3. Namely $J/3^q\in S$ iff $F(q,J)$.
To see that this is well-defined, start at the signed value $-J/3^q$,
allow $U$ always and $D$ on even numerators (with odd denominator).
Membership means that every such trajectory stays strictly negative.
The first $U$ can follow $e$ halvings as specified above. After $q$
upward steps the value is integral, and negative integers remain
negative. This interpretation does not depend on whether the fraction
has been reduced.

For a positive integer $n$, write
$$
 G_q(n)=\max 2^b y
$$
over all words from $n$ to $y$ with exactly $q$ upward steps and any
number $b$ of halvings. Equivalently
$$
 G_0(n)=n,\qquad
 G_q(n)=\max_{0\le e\le v_2(n)}
 2^e G_{q-1}(3n/2^e+1).
$$
This proves the maximum is finite. In fact
$3^q n\le G_q(n)\le 4^q n$, since halvings preserve the product $2^b y$
and upward steps multiply it by $3+1/y$.

**Exact identity.** For every $B,q\ge0$,
$$
 F(q,2^B-3^q n)\quad\Longleftrightarrow\quad G_q(n)<2^B. \tag{1}
$$
For $q=0$ this is immediate. For $q>0$, if $J=2^B-3^q n\le0$,
both sides are false. Otherwise $v_2(J)=v_2(n)<B$. After $e$ halvings
and one upward step the new numerator in the recursion is
$$
 J/2^e-3^{q-1}=2^{B-e}-3^{q-1}(3n/2^e+1),
$$
so induction proves (1).

## 2. The accuracy of a single signed obstruction

For a halving budget $H$, let $M=M_H(n)$ be the largest ratio
$R=2^b/3^a$ achievable with $b\le H$ and any $a$. Put
$$
 D_H(n)=\inf\{d\in S\ :\ n+d\equiv0\pmod {2^H}\}
$$
using odd-denominator congruences. This set is nonempty, for example
by taking a sufficiently large positive integer $d$ in the class.

**Comparison.** $M/2\le D_H(n)\le (K+1)M$ where $K$ is the absolute
constant from [the offset theorem](offset.md). The lower inequality
does not need that theorem.

In fact every word from $n$ with $b\le H$ also works at $-d$. The outputs
differ by $(n+d)3^a/2^b$, which is divisible by $2^{H-b}$ in the
odd-denominator sense, justifying each halving. Thus its normalized
offset $C=Ry-n$ satisfies $C<d$. Appending arbitrarily many $U$ makes
the offset tend to $C+R/2$, proving the lower inequality.

Conversely take $q=\lceil\log_3(2^H/M)\rceil\ge0$. Pick
$d\in(KM,(K+1)M]$ of form $2^H t/3^q-n$ with $t$ integral. This is
possible since the spacing is $\le M$. Every signed path from $-d$
through at most $H$ halvings translates to one from $n$, so it stays
negative by $C\le KM<d$. At halving $H$ there have been at least $q$
upward steps, hence the signed value is now an integer. It cannot later
become nonnegative.

## 3. Recovering the minimum step count

Define
$$
 B(q)=\lceil\log_2(2n3^q)\rceil,\qquad
 Q(n)=\min\{q\ge0:\ F(q,2^{B(q)}-3^q n)\ \text{is false}\}.
$$

**Theorem.** This minimum exists and
$$
 \tau(n)=L+(1+\alpha)Q(n)+O(1). \tag{2}
$$
In particular a uniform logarithmic bound is equivalent to
$Q(n)=O(L)$ as $n\to\infty$. The integer test is not claimed to be a
fast algorithm.

Let $h$ be the first $H$ with $M_H(n)\ge n$, finite by reachability.
We repeatedly use the following observation. At any $H$ with $M_H(n)\ge c n$
for fixed $c>0$, the maximizing endpoint is at most $1/c+K$ by the
offset theorem. One can go from there to 1 and repeat the loop $UDD$
at 1, if necessary, to obtain ratio strictly above $6n$ in $O_c(1)$
additional steps. In particular $h\le H+O_c(1)$.

A maximizing path at $h$ has $b=h$ and $a\le(h-L)/\alpha$. Conversely
any solution with counts $a,b$ has $b\ge h$ and $2^b/3^a\le M_b(n)
\le 2^{b-h+1}n$, since one more halving can at most double the maximum.
Thus
$$
 \tau(n)=h+(h-L)/\alpha+O(1). \tag{3}
$$

When the test at $q$ succeeds, $d=2^{B(q)}/3^q-n\in S$ and $n\le d<3n$,
forcing $M_{B(q)}(n)<6n$ by Section 2. Consequently $B(q)\le h+O(1)$,
so some test must fail. When it fails, (1) gives a word with $q$ ups
and $2^b y\ge2^{B(q)}$. If $b>B(q)$ its prefix at $B(q)$ has ratio
at least $2^{B(q)}/3^q\ge2n$. Otherwise the word has offset
$C\ge 2^{B(q)}/3^q-n\ge n$. In either case $M_{B(q)}(n)\ge c n$ for
an absolute $c>0$, giving $B(q)\ge h-O(1)$. Applying both estimates at
the first failure and the preceding test ($B(0)\le h+2$ if needed)
yields $B(Q(n))=h+O(1)$. Equation (3) proves (2).

## 4. A single extremal sequence

Set
$$
 m_q=\min_{n\ge1}G_q(n),\qquad
 b_q=\min\{B\ge0:\exists\ 0<J<2^B,\quad
     3^q\mid 2^B-J,\quad F(q,J)\}.
$$
By (1), $b_q=1+\lfloor\log_2 m_q\rfloor$. The minimum is over an
effectively finite range, since $G_q(n)\ge 3^q n$ and $G_q(1)=4^q$,
the latter attained by $q$ copies of $UDD$. Thus
$\alpha q<b_q\le 2q+1$.

**Theorem.** A uniform bound $\tau(n)=O(\log n)$ is equivalent to
$$
 \liminf_{q\to\infty} b_q/q>\alpha,
 \quad\text{or equivalently}\quad
 \liminf_{q\to\infty}m_q^{1/q}>3. \tag{4}
$$

If (4) holds, $m_q\ge 2^{(\alpha+\delta)q}$ for some $\delta>0$ at
large $q$. Choose $q$ large with $\delta q>L+2$. Then $G_q(n)$ exceeds
$2^{B(q)}$, and (2) proves the logarithmic bound. Conversely assume
$\tau(n)\le C\log_2 n$ for $n\ge2$. If $\log_2 n\ge\eta q$, use
$G_q(n)\ge3^q n$. Otherwise a solution to 1 uses $a\le C\eta q$ ups
and has $2^b\ge 3^a n$. Pad it with $q-a$ copies of $UDD$. For
$C\eta\le 1/2$ this gives
$$
 G_q(n)\ge 2^b4^{q-a}\ge3^q(4/3)^{q/2}
$$
also for $n=1$, proving (4).

The same argument quantifies partial improvements. For any fixed
$p\ge1$, a uniform bound $\tau(n)=O(L^p)$ is equivalent to
$\log_2(m_q/3^q)\gg q^{1/p}$. In the forward direction split at
$L=\eta q^{1/p}$, taking $C\eta^p\le1/2$. In the reverse direction
take $q=O(L^p)$ large enough to make the lower bound exceed $L+2$.
Thus the power saving requested in the research brief corresponds
precisely to beating exponent $1/2$ by a fixed amount for this sequence.

There is also a direct proof of the reverse implication needing only
qualitative reachability for small inputs. Choose $q=O(L^p)$ so
$G_q(n)\ge2n3^q$. A realizing word has $C\ge n$ and
$2^b\le 4^q n$. Its largest prefix ratio $r$ is at least $3n/q$ by
summing the $q$ offset increments. The endpoint at that maximum
is at most $n/r+q/3\le 2q/3$. Thus we can spend $O(L^p)$ steps
reaching an input whose logarithm is at most $L/2$ for large $n$,
and iterate with a converging geometric sum.

## 5. Two tempting simplifications

### Always strip every factor of two

Replace the conjunction in $F$ by the single choice $e=v_2(J)$,
giving $F_{\mathrm{gr}}$, and define $Q_{\mathrm{gr}}(n)$ analogously
(taking $\infty$ if no failure occurs). This tests **ordinary** Collatz.
In fact
$$
 Q_{\mathrm{gr}}(n)=O(\log n)
$$
for all sufficiently large $n$ is equivalent to ordinary Collatz
reaching some fixed finite set in $O(\log n)$ steps, uniformly. This
does not assert which finite cycles exist. Even if the bound is only
assumed for large $n$, the resulting ordinary dynamics are eventually
periodic with a bounded set of cyclic states.

For the forward implication, (1) still holds with the greedy recurrence
and the single ordinary trajectory up to its $q$-th upward step. If the
first failure is $q=O(\log n)$, the argument of Section 3 up to that
point gives either an ordinary prefix of ratio $\ge2n$, or an ordinary
prefix of offset $\ge n$, with $O(\log n)$ total steps in either case.
In the latter case the largest ratio along the prefix is
$\gg n/\log n$ by summing the upward increments. At the first
occurrence of the largest ratio the endpoint is $O(\log n)$, since
its normalized offset is at most that ratio times the prefix length.
The former case gives the same conclusion, also by stopping at a
maximum. Repeat until below a fixed threshold, using that the next
logarithm is at most half the current logarithm for large inputs.
The finite set must then be visited repeatedly, proving eventual
periodicity. All excursions between visits start at one of finitely
many values and follow deterministic steps, so they have bounded
length and size.

Conversely suppose such a finite set is always reached in logarithmic
time from large inputs. The same repeated-visit argument bounds all
later values by an absolute constant $Z$. For large $n$ write $a$ for
the number of ups used on the initial segment. The product $2^b y$
grows by a factor $\ge3$ at each up, and by a factor $\ge3+1/Z$ after
that segment. Taking $q=a+O_Z(1)$ with a sufficiently large additive
constant therefore gives $2^b y>4n3^q\ge2^{B(q)}$, proving failure.

### Is $m_q=4^q$ exactly?

No. This clean guess would imply a uniform bound
$\tau(n)\le(3/\ln(4/3))\ln n+O(1)$ by taking
$q=\lceil (L+2)/(2-\alpha)\rceil$ in (2). Its failure does not refute
that bound.

Indeed, the guess for all $q$ is equivalent to every $n$ admitting
some solution with $b\ge2a$. If such a solution exists, padding by
$UDD$ shows $G_q(n)/4^q\ge1$ for $q\ge a$. This quotient is
nonincreasing, by the per-up growth bound 4, so all $q$ work.
If no such solution exists from $n$, a path with $q$ ups that visits 1
has $2^b y/4^q\le1/2$ by measuring the quotient on that visit and then
using monotonicity. A path avoiding 1 has quotient $\le n(7/8)^q$
since $3+1/x\le7/2$ there. This is less than 1 for large $q$.

The [bounded search](sharp.md) below finds a counterexample to
$b\ge2a$ at $n=17895$. In particular $m_q<4^q$ for all $q\ge74$.
