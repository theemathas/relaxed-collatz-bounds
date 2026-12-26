# Detecting ordinary dynamics from typical constrained lengths

This note treats an exception cap in the **first** $B$ halvings
separately from one in the rest of a path. It gives an equivalence
with ordinary Collatz, numerical obstructions up to six exceptions
and a conditional connection with ordinary $3x-1$ cycles.

Fix $0<\theta<1$. For integer $L\to\infty$ put $B=\lfloor\theta L\rfloor$,
$H=2^{L-B}$ and take
$$
       n=2^B y+d,\qquad 0\le d<2^B,\quad H\le y<2H
$$
with $y$ uniform integral. We can specify $d$ by a signed integer,
reducing modulo $2^B$ first. Put $\alpha=\log_2 3$, $c_0=3/(2-\alpha)$
and $c=c_*\ln2$ for [the optimal relaxed coefficient per bit](../speed/proof.md).
Use the [finite optimum](charge.md#3-the-eventual-value-of-the-finite-problems)
$A=A_{B,E}(d)$ for any nonnegative integer cap $E=o(L)$, including
fixed caps and zero. Use $2^B$ as representative if $d=0$.
Eligibility and exceptions through halving $B$ are determined by those
$B$ bits. Reaching 1 or even $[1,L]$ requires at least $B$ halvings
since $n/2^B\ge H>L$ for large $L$.

## 1. Three ways to finish

Require at most $E$ exceptions up to the $B$th halving inclusive.
Minimize length with one of the following additional requirements.

| Requirement after halving $B$ | Coefficient $s$ |
|---|---|
| Reach 1 with unrestricted exceptions | $c$ |
| Reach 1 with at most $F$ more exceptions, $F\to\infty$, $F=o(L)$ | $c_0$ |
| Reach $[1,L]$ with ordinary steps only | $c_0$ |

**Theorem.** In each case the optimum, counted as infinity on failure,
is
$$
              B+A+s(L-B+\alpha A)+o_P(L).                     \tag{1}
$$
This holds along **any** allowed sequence of residues and budgets.
The corresponding lower bound for $s=c_0$ also holds with any
$F=o(L)$, including zero, when reaching 1. In particular it holds
with an overall cap of $E$ if $A$ is calculated with that cap.

**Proof.** There are at most $\exp(o(L))$ possible prefix words.
Ordinary steps are forced except at specified exception times.
Each exception on an even input gives an odd output. Thus
there are at most $B+2E$ ups through halving $B$, by decomposing
at the halvings. Choosing at most $E$ exception positions among
$2B+2E$ slots gives the stated estimate by the binomial bound.
Every such valid prefix, with $a$ ups, ends at
$$
             3^a y+w,\qquad 0\le w<2\cdot3^a .
$$
This follows from $3^a d/2^B<3^a$ and an additive part at most
$\sum_{j<a}3^j$. The scale in bits is $U=L-B+\alpha a\asymp L$.
If $w\ge3^a$, increase $H$ by one and reduce $w$ by $3^a$,
translating the interval by one. The law differs from the law
on that full new interval by $O(1/H)$ in total variation.
The scale changes by $o(1)$ and the new step is still odd,
supported only at 3. One fixed positive lower bound for $\log_2 H/U$
works for all prefixes.

For the first row use [the progression theorem](progressions.md) at
this odd step. Its lower failure probability at any fixed tolerance
times $L$ is exponentially small in $L$, so we can test all prefixes.
For the second use [the sparse progression theorem](sparse-progressions.md).
For the lower bound artificially allow $G$ more exceptions, with
$$
          1+F+(\ln L)^2+\ln(\#\text{prefixes})=o(G),
                                  \qquad G=o(L).
$$
The lower failure bound there is $O(e^{-c_1 G})$ at a loss
$O(\sqrt{UG})=o(L)$ on the odd-step progression, sufficient after
the union bound. This applies also to the third row since a visit
to $[1,L]$ can be completed to 1 in $O((1+\ln L)^2)$ steps by
[the quadratic bound](../../LEAN.md). This argument only uses
probability estimates for deterministic prefixes. It allows a path
selected using all the high bits.

For upper bounds take a single deterministic optimal prefix. Use the
upper bounds of the same two theorems at the actual budgets, and for
the third row apply [the timed ordinary progression theorem](ordinary-progressions.md)
with $Z=L$, using the last line of its table and arbitrarily small
fixed tolerance. All upper failure probabilities tend to zero.
Since $B+a+sU$ is increasing in $a$, this proves (1).

## 2. A test for ordinary Collatz and the minimum exception count

Fix **any positive integer** $d$ and a fixed nonnegative integer $E$.
A path from $d$ to 1 with at most $E$ exceptions exists if and only
if the ratio of the optimum in any one row to $L$ tends in probability
to
$$
        \frac32\theta+s(1-\theta+\alpha\theta/2).              \tag{2}
$$
If no such path exists, the ratio exceeds (2) by at least
$$
    \theta(1+\alpha s)\left(\frac1{\log_2(7/2)}-\frac12\right)
                         -o_P(1).                             \tag{3}
$$
These assertions follow immediately from (4)–(5) of
[the charge proof](charge.md). Thus the least $E$ passing the test
is exactly the minimum number of exceptions from $d$ to 1.

In particular (2) for **the third row** with $E=0$ simplifies to
$c_0$, independently of $\theta$. Ordinary Collatz is equivalent to
the following statement for any one fixed $\theta\in(0,1)$.
For every fixed positive $d$, on the indicated lifts of $d$ the
ordinary time to $[1,L]$ divided by $L$ tends in probability to $c_0$.
Even a positive limsup probability of beating (2) plus **half** the
gap in (3), for every such $d$, suffices. This comparison concerns
ordinary trajectories to a moving threshold. Its proof above uses
the estimates for relaxed paths. The first row gives another
equivalence phrased wholly in terms of reaching 1, with the tail
of the path free to use exceptions.

No uniformity in $d$ of the stabilization index in (4) of the charge
proof is implicit. The test is asymptotic and does not decide ordinary
Collatz in finite time.

## 3. Negative representatives

Use $d=-1$. The signed model through halving $B$ now starts at $-1$
and stays negative. Upon negation this is the positive $3x-1$
process from 1, with exactly the same exception charges. For a fixed
$E$ suppose all states visited from 1 with at most $E$ exceptions
in this latter process form a finite set. Let $\lambda_E$ be the
least ratio of ups to halvings on an **ordinary** cycle in that set.
Then
$$
                   A_{B,E}(-1)=\lambda_E B+O_E(1).             \tag{4}
$$
Indeed every path has at most $E+1$ ordinary pieces. Each has a
bounded preperiod and then repeats a cycle, so discarding bounded
initial and final portions gives the lower bound. Reach an optimal
cycle and repeat it to get the matching upper bound.

For $E=0,\ldots,6$ one can verify this finiteness without assumptions.
Run the following from the repository root with Python 3 and assertions
enabled.

~~~sh
python3 -B research/recurrence/negative.py
~~~

The columns are cap, set size, maximum state, minimum ratio and list
of newly found ordinary cycles as (minimum state, ups, halvings).

~~~text
0 2 2 1 [(1, 1, 1)]
1 7 20 2/3 [(5, 2, 3)]
2 40 272 7/11 [(17, 7, 11)]
3 351 33212 7/11 []
4 3119 2879552 7/11 []
5 32937 919156736 7/11 []
6 360284 1146162045836 7/11 []
~~~

[The check](negative.py) takes ordinary closure from each new state.
The initial seed is 1. Each later frontier comprises the exceptional
successors of newly visited even states, with previously known states
removed. The successors from older states have already been included,
so induction proves full coverage. On a repeat within the current walk
the loop is counted once. Stops at previously processed states can add
no further ordinary cycles. All integers use arbitrary precision.

Taking $\theta$ arbitrarily close to 1 in (1), with a hard **total**
cap $E$, gives
$$
       \limsup_{n\to\infty}\frac{\tau_E(n)}{\ln n}
          \ge \frac{1+(1+c_0\alpha)\lambda_E}{\ln2}.           \tag{5}
$$
This allows infinite values. The same lower bound holds for time
to $[1,\lfloor\log_2 n\rfloor]$ under that cap, by the same
completion argument as in Section 1. On the displayed progressions
the latter optimum actually has the rate in (1) for $s=c_0$,
since the third row gives an upper bound too.

## 4. Conditional dichotomy for very slowly growing caps

Assume here that every positive ordinary $3x-1$ orbit is eventually
periodic. This assumption is open. By induction on $E$, ordinary
closure of each finite set of exceptional successors is then finite.
Thus (4) holds for every fixed cap, and
$$
  \lambda=\lim_{E\to\infty}\lambda_E
          =\inf_{\text{ordinary }3x-1\ \text{cycles}} a/b .
$$
Indeed cycle states are prime to 3, so every cycle can be reached
from 1 with finitely many exceptions by
[the signed theorem](../reverse/universal.md).
On a cycle $2^b=\prod_{U\text{ at }x}(3-1/x)$, so each ratio
$a/b$ exceeds $1/\alpha$. Infinitely many cycles would give
$\lambda=1/\alpha$ since their minimum states are unbounded and
the factors tend to 3 uniformly as those minima grow.

There is an integer function $E_0(L)\to\infty$, $E_0(L)=o(L)$,
such that for every **overall** budget $E(L)\to\infty$ with
$E(L)\le E_0(L)$, on our lifts of $-1$,
$$
 \frac{\tau_{E(L)}(n)}L\ \longrightarrow\
 \theta(1+\lambda)+c_0(1-\theta+\alpha\theta\lambda)
                     \quad\text{in probability}.              \tag{6}
$$
Indeed by (4) choose increasing thresholds $L_j\ge j^2$ after
which $|A_{B,i}(-1)/B-\lambda_i|\le 1/j$ holds for all $i\le j$.
Take $E_0(L)=\max\{j:L\ge L_j\}$ (zero if empty).
Use the lower bound in (1) with all the budget available initially.
For the upper bound split the budget in half and use the second
row. Both prefix ratios tend to $\lambda$.

In the case of infinitely many cycles (6) holds for **all**
$E\to\infty$ with $E=o(L)$. The upper bound still follows by
restricting to $\min(E,E_0)$, and $A_{B,E}(-1)\ge B/\alpha$ always
holds by the signed endpoint inequality. Conversely, under the
periodicity assumption the limit in (6) with $\lambda=1/\alpha$
for every diverging sublinear cap would force infinitely many
ordinary cycles. The implication from infinitely many cycles alone
does not need periodicity elsewhere. In that case repeat any one
of the reachable cycles after a fixed prefix, then take the infimum
over them in the upper bound.

If instead every ordinary orbit enters one of the three cycles in
Section 3, (6) applies with $\lambda=7/11$. There is no estimate
here for how quickly $E_0$ could then grow. In particular the
calculation through six exceptions cannot be extrapolated to
arbitrarily many.
