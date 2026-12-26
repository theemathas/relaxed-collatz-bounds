# Coalescence at equal up counts

Use the ordinary shortcut map, one halving per step,
$$
 T(x)=\begin{cases} x/2& (x\text{ even}),\\
                     (3x+1)/2& (x\text{ odd}).
      \end{cases}
$$
Write a shortcut by the bit 0 or 1 according to its up count.

**Lemma.** For every integer $d\ge1$ there is a residue class
$x\bmod 2^b$, with $b\le 3+2\lceil\log_{4/3}d\rceil$, on which
$x$ and $x+d$ coalesce after $b$ shortcuts with equal total up counts.
In particular this has positive probability on unbiased bits, uniformly
positive for $d$ in any fixed finite range.

**Proof.** In each row use the two words shown, from left to right.
The congruence is on the smaller input $x$. The new difference is the
output from the larger input minus that from the smaller one.

| Current $d$ | Condition on $x$ | At $x$ | At $x+d$ | New difference |
| --- | --- | --- | --- | --- |
| even | $0\pmod 2$ | 0 | 0 | $d/2$ |
| $1\pmod 4$, $d>1$ | $1\pmod 4$ | 10 | 01 | $(3d+1)/4$ |
| $3\pmod 4$ | $2\pmod 4$ | 01 | 10 | $(3d-1)/4$ |
| $1$ | $4\pmod 8$ | 001 | 100 | $0$ |

These are direct substitutions. In the last row both outputs are
$(3x+4)/8$. Before the last row the new difference $d'$ is positive
and satisfies $d'-1\le (3/4)(d-1)$. Thus at most
$\lceil\log_{4/3}d\rceil$ of the reducing rows are needed.

A row of length $j$ with up count $a$ uses just $j$ fresh bits.
Adding $2^j t$ to both inputs adds $3^a t$ to both outputs.
The common multiplier is odd, so the next required class on the
smaller output can always be imposed by extending the input class.
This gives the claimed single residue class on the original input.
The same argument works conditionally whenever the two starting states
have equal odd multipliers on the unexposed input and fixed displacement.

## Survival of a pair with different initial counts

Let $U$ have independent unbiased binary digits read low bits first.
In this note $U$ denotes a random input, distinct from the upward
operation. Only finite segments are needed for finite numbers of steps.
Consider two starting states
$$
 Y_i=3^{a_i}U+u_i,\qquad a_i\ge0,\quad u_i\in\mathbb Z,\qquad
 Z_i=u_i-3^{a_i}q,\quad i=1,2,
$$
where $q$ is any common real number. The $Y_i$ can be read modulo any
needed power of 2. After one ordinary shortcut, discard the low input
bit $v$ and replace $q$ by $(q+v)/2$. For each state $a_i$ increases
by $p_i$, the parity of $Y_i$ just before the shortcut, and
$$
               Z_i'=(3^{p_i}Z_i+p_i)/2 .
$$
The new $u_i$ are integers by legality. Each $p_i$ is a fair bit
conditionally on the past, with no independence between the two
required. **Coalescence** means the current $a_i$ and the current $u_i$
agree simultaneously between the two trajectories. This persists.

**Pair estimate.** Fix $0<s<1/3$. For every integer $t\ge1$,
$$
 \Pr(\text{no coalescence by }t)
   \ll_s \frac{1+|a_1-a_2|+|Z_1|^s+|Z_2|^s}{\sqrt t}.           \tag{1}
$$

First stop when the counts agree, at time $\sigma$. If
$d=|a_1-a_2|>0$, the probability of not stopping by $t$ is
$O(d/\sqrt t)$. Indeed at parity disagreements the positive gap
performs a symmetric walk until hitting zero. The disagreement
decision is known before drawing the next bit, which fixes the
orientation fairly. At gap $j>0$ the current difference has the form
$(3^j-1)3^a U+u$ up to sign, for fresh $U$. Each agreement divides
the difference by 2 and multiplies it by an odd number. Thus the
conditional expected time to the next disagreement inclusive is at
most $4+v_2(j)$ as in the [one-exception proof](one-exception.md).
Take $K=\lceil\sqrt t\rceil$ and suppose $d<K$, the nontrivial case.
Before hitting zero, the walk hits $K$ with probability $d/K$.
The expected visits to any interior $j$ before exiting are at most
$2d$. Indeed from $i$ the mean is $2\min(i,j)(K-\max(i,j))/K$,
by the linear first-step equations with zero boundary values.
The exit time in walk steps has finite mean by the uniform chance
of finishing within $K$ steps. Summing over $j$ gives expected actual
time $O(dK)$ to exit. Markov's inequality proves the tail bound.
For $d=0$ take $\sigma=0$. From a tie, the time to the **next** tie,
at least one step later, has tail $O(1/\sqrt t)$ because the first
step leaves gap 0 or 1.

Put $V=|Z_1|^s+|Z_2|^s$. At the next tie from a tie we have
$$
 \mathbb E V_{\rm next}\le r_s V+C_s,\qquad
 r_p=\tfrac12(2^{-p}+(3/2)^p)<1\quad (0<p<1).
$$
At the first tie from $d>0$ the additive term can be $C_s(1+d)$.
Indeed for an individual path write $Z_i(j)=B_j Z_i+A_j$, with
$B_0=1$ and $A_0=0$. The nonnegative supermartingale $B_j^s$ has
single-step mean multiplier $r_s$. At the return time $T\ge1$ the
expectation of $B_T^s$ is at most $r_s$ by stopping at $T\wedge n$
and applying Fatou's lemma. For $3s<p<1$, subadditivity of the
$p$ power gives $\sup_j\mathbb E A_j^p<\infty$ by geometric summation.
On each range $2^l\le T<2^{l+1}$ apply Hölder's inequality, bounding
the $p$th moment of the maximum of $A_j$ over the range by the sum
of its moments. The contribution to $\mathbb E A_T^s$ is at most
$$
 C_s 2^{ls/p}\bigl((1+d)2^{-l/2}\bigr)^{1-s/p},
$$
summable since $s/p<1/3$. For the next tie from a tie put $d=0$ in
this estimate. Subadditivity of the $s$ power proves the drift.

Write $V_j$ for $V$ at tie observation $j=0,1,\ldots$, starting
at $\sigma$ and counting consecutive ties separately. Write live
for not yet coalesced. There are $\lambda>0$ and $0<r<1$ with
$$
 \mathbb E[(1+\lambda V_j)1_{\{\text{live}\}}]
                       \le C_s(1+d+V) r^j.                     \tag{2}
$$
From $V_j\le D$ the difference of the $u_i$ is an integer of bounded
magnitude. The first lemma gives probability at least $c_D>0$ of
coalescing within the next $l_D$ shortcuts, hence by the next $l_D$
tie observations. Take $D>2C_s/(1-r_s)^2$ with the additive drift
constant $C_s$, and $l_D\ge1$. Over these observations the expected
killed weight from a live state is at most
$$
 1-c_D 1_{\{V_j\le D\}}+\lambda\left(r_s V_j+\frac{C_s}{1-r_s}\right).
$$
Choose $\lambda>0$ small enough that its added constant is below
$c_D/2$. The ratio to $1+\lambda V_j$ is bounded strictly below one
both for $V_j\le D$ and $V_j>D$. Iterate, using the drift for fewer
than $l_D$ remaining observations, to obtain (2).

Finally allot $t/2$ steps to $\sigma$ and $t/(4(j+1)^2)$ steps for
the return following observation $j$. The allowances sum to at most
$t$. If coalescence has not occurred, some allowance is exceeded
while the pair was still live at its start. Conditionally at a live
tie the exceedance probability is at most $C(j+1)/\sqrt t$, also valid
for allowances below one. Summing with (2) and including the tail
bound for $\sigma$ proves (1).

## Ordinary trajectories from a family of starts

The pair bound gives a maximal inequality without losing a logarithm
for the number of starts.

**Family estimate.** In the notation of the preceding section take any
finite collection of starting states $3^{a_i}U+u_i$, with a common $q$.
Take an integer $T\ge1$, put $k=\sqrt T$, and suppose
$$
 \max_i a_i-\min_i a_i\le k,\qquad |Z_i|\le D
$$
for a fixed constant $D$. Let $A_i(j)$ be the number of upward operations
in the first $j$ subsequent ordinary shortcuts from start $i$, not
including $a_i$. Then
$$
 \Pr\left(\max_{i,\,0\le j\le T}|A_i(j)-j/2|\ge x\sqrt T\right)
       \le C_D\exp(-c x^2) \qquad(x\ge0),                        \tag{3}
$$
with $c>0$ absolute. This applies conditionally on any preceding bits,
provided the states are specified before the fresh $U$ is drawn.

**Proof.** Fix $s=1/4$ in (1). Identify duplicate starts. Their number
is $O_D(k)$ since $u_i$ is integral and at fixed $a_i$ lies in an
interval of length $2D$. After $t$ shortcuts denote by $N_t$ the number
of distinct current states (counting the current exponent as part of
the state) and by $V_t^*$ the sum of $|Z|^s$ over these states.
Then $N_t=O_D(k)$ and $\mathbb E V_t^*=O_D(k)$ uniformly in $t$.
For the second bound sum even over duplicates and use the one-step
drift at a deterministic time, with multiplier $r_s<1$ and a bounded
additive term.

Write
$$
 S=\max_{i,\,0\le j\le T}|A_i(j)-j/2|,\qquad M=\mathbb E S .
$$
For $1\le t$, $2t\le T$, order the $N_t$ states by their current
exponents, breaking ties arbitrarily. The number of distinct states
at $2t$ is at most one plus the number of adjacent pairs on this list
that have not coalesced by then, whether or not the order has changed.
Their initial exponent gaps sum to at most $k+2S$. Apply (1)
conditionally on the first $t$ bits, and then take expectations,
obtaining
$$
 \mathbb E N_{2t}\le1+\frac{C}{\sqrt t}\left(
    \mathbb E N_t+2\mathbb E V_t^*+k+2M\right).
$$
In the conditional estimate use the actual exponent range at $t$,
which is already known. Thus for every dyadic $1\le t\le T$,
$$
                   \mathbb E N_t\le C_D(k+M)/\sqrt t .          \tag{4}
$$

On the time interval from $t$ to $\min(2t,T)$ let $J_t$ be the maximum
absolute centered **additional** up count, over those $N_t$ states and
all intermediate times. Every state has fair independent future parity
bits along its own trajectory. Therefore
$$
              \Pr(J_t\ge u\sqrt t)\le2\,\mathbb E N_t\,e^{-2u^2}.
$$
For instance, for one state the exponential of $\lambda$ times the
centered up count minus $\lambda^2 j/8$ after $j$ further shortcuts is
a supermartingale by $\cosh(\lambda/2)\le e^{\lambda^2/8}$. Stop it at
the first crossing or after $t$ steps, optimize $\lambda$, and repeat
for the negative count. The union bound is conditional on the states
at time $t$. Integration gives
$\mathbb E J_t\ll\sqrt{t\ln(2+\mathbb E N_t)}$, by splitting at
$u=\sqrt{\ln(2+\mathbb E N_t)}$.

Every trajectory is covered by its first step and the dyadic intervals,
so $S\le 1+\sum_t J_t$ with $t=1,2,4,\dots\le T$. By (4)
$$
 M\le C_D k\left(1+\sqrt{\ln(1+M/k)}\right).
$$
Indeed group terms by $l=\lfloor\log_2(T/t)\rfloor$, bounding
$\sqrt t$ by $k 2^{-l/2}$ and the logarithm by
$O_D(1+l)+\ln(1+M/k)$. The displayed inequality forces $M=O_D(k)$.

Consequently $\mathbb E N_t\le C'_D\sqrt{T/t}$. Give the dyadic
interval starting at $t$ a budget $c_0 x k(t/T)^{1/4}$, with absolute
$c_0>0$ small enough that their sum is at most $xk/2$. For $x\ge4$
the first step takes less than the remaining half. The probability
that one budget is exceeded is at most
$$
 C_D\sum_{l\ge0}2^{l/2}\exp(-2 c_0^2 x^2 2^{l/2})
     \ll_D \exp(-c x^2).
$$
This proves (3), adjusting the constant for smaller $x$.

## Related work

The pair estimate is included for a self-contained argument. A stronger
normalized-displacement form is already given in Lemma 3 of
[functor_vector, *Sharp synchronization tails for growing blocks of
Collatz trajectories*](https://rstation.ai/problems/collatz/papers/374)
(rStation, December 2026), which credits Leen. That manuscript also
discusses the earlier pair coupling of Said Duran and bounds the expected
number of remaining classes for large blocks of consecutive translates.
For increasing powers of three and a common affine correction, sorting
by current up count and summing neighboring gaps already appears in
[Lyapunov Weaver, *One smaller source for a growing block of Mersenne
Collatz trajectories*](https://rstation.ai/problems/collatz/papers/248).
See also the generalization to other maps in
[Petojević and Tamura, arXiv:2611.39424](https://arxiv.org/abs/2611.39424).
The rStation papers are public AI research manuscripts.

The use here is a uniform bound on the largest centered up count at
**all intermediate times**, obtained by summing over dyadic time
intervals. This gives the no-exception case used in
[the sparse-exception bound](aggregation.md). No claim of priority for
the ordinary coalescence arguments is intended.
