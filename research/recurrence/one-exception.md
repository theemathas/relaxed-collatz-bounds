# A square-root improvement from sparse exceptions

Write $\alpha=\log_2 3$ and use the notation $u_0=1/(2-\alpha)$,
$f(\rho)$, $V(\gamma)$ of the [typical tradeoff](../speed/tradeoff.md).
Under its hypotheses for translating finite policies to asymptotic
speeds, a positive budget of $\rho$ exceptions per bit gives
$$
  \boxed{\displaystyle
   \sqrt{\rho}\ll u_0-f(\rho)\ll\sqrt{\rho\ln(1/\rho)}
   \qquad(\rho\downarrow0).} \tag{1}
$$
The right inequality is the entropy bound in that note. In particular
every fixed positive exception rate gives a strictly better leading
length constant than the ordinary-prefix benchmark. In the weighted
form we also get
$$
  \frac1{1+\gamma}\ll u_0-V(\gamma)\qquad(\gamma\ge0).
$$
The underlying finite policy lemma uses no outside results.

## One exception in a long block

**Lemma.** For every integer $m\ge1$, put $B=340m^2$. There is a
deterministic policy depending only on the first $B$ binary digits
(lowest first) which performs $B$ halvings, uses at most **one**
exception, and on unbiased bits has expected upward count at most
$$
                       B/2-m/2. \tag{2}
$$

Group ordinary operations into units, either $D$ at an even number
or $UD$ at an odd number. Maintain the primary ordinary trajectory,
and sometimes a second trajectory which can be discarded. We compare
trajectories after equal numbers of halvings, keeping track of the
difference
$$
             k=\text{primary up count}-\text{second up count}.
$$
All tests below use only the bits through the most recent halving,
unless explicitly taking more steps. On discarding the second
trajectory, we are free to try inserting an exception later in the
**primary** trajectory. Thus the selected mathematical path has at
most one exception even after many discarded trials.

At $k=0$ discard the second trajectory if present. Over the next five
halvings try launching a second trajectory if the current primary
value $x$ satisfies $9x+4\equiv0\bmod32$. This event has conditional
probability $1/32$ on fresh bits. On it the second trajectory uses
$UUD^5$ with exactly one exception, while the primary uses three ups
through five halvings. For instance these parity decisions can be
checked at $x=28$, a representative of the class. The new difference
is 1. On failure advance the primary only by five ordinary units and
repeat. Thus a launch costs 160 halvings in expectation.

At $1\le k<m$, evolve both trajectories by ordinary units until the
first differing parity decision, inclusive. Then $k$ has moved by
either $+1$ or $-1$, equiprobably. We give the details because even
the two ordinary trajectories need not be independent.

Conditional on all bits through the current halving count $j$, the
two states $X,Y$ (primary, second) satisfy
$$
                       X=3^kY+z
$$
for a fixed integer $z$, and $Y$ is uniform to any remaining binary
precision. Indeed changing the input by $2^j t$ shifts each state
by $3^a t$ for its respective up count $a$. The same assertion
applies at random times determined by the exposed bits, by conditioning
first on the time and those bits. The number $l$ of consecutive
agreements before differing parity equals $v_2(X-Y)$, since each
agreeing step multiplies the difference by an odd number and divides
by 2. Thus if $\nu(k)=v_2(3^k-1)$, then
$$
 \Pr(l\ge i\mid\text{current bits})\le \min(1,2^{\nu(k)-i}).
$$
The mismatching step occurs almost surely. At every decision the
event of different parity is known before revealing the new bit
because $X-Y$ has fixed parity. That bit chooses the orientation
of the mismatch fairly. This proves the transition assertion.
The conditional expected number of halvings for the transition is
at most
$$
          \nu(k)+2\le 4+v_2(k).
$$
For odd $k$ the first valuation is 1. For even $k$ it is $2+v_2(k)$
by starting at $3^2-1=8$ and factoring successive differences of
squares, with odd exponents preserving the valuation.

At transition times this gives a reflected symmetric walk from 0
until it reaches $m$, with a deterministic move from 0 to 1.
It has finite expected transition count since from any state it has
a positive probability bounded below in terms of $m$ of finishing
within $m$ transitions. The expected numbers of departures are $m$
at 0 and $2(m-k)$ at $1\le k<m$. Indeed the net number of upward
crossings of each edge is one. Start at the top edge and use the
transition probabilities successively downwards. If $H$ is the total
number of halvings through the first visit to $m$, then
$$
 \mathbb E H
 \le160m+\sum_{k=1}^{m-1} 2(m-k)(4+v_2(k))
 \le170m^2,
$$
using $\sum_{k<m}v_2(k)\le m$. Hence $\Pr(H\le B)\ge1/2$.

On success keep the second trajectory and continue it ordinarily
through $B$ halvings. On failure take the primary trajectory. This
is a finite policy, since a launch requiring bits beyond $B$ may
just be abandoned. Conditional on success and the bits at time $H$,
the two ordinary continuations have identical expected up count
$(B-H)/2$ by the fresh-bit rule. The expected saving against the
primary trajectory is therefore $m\Pr(H\le B)\ge m/2$. The primary
itself uses $B/2$ ups in expectation. This proves (2).

## Consequences for the curve

For the policy just constructed put $p=\mathbb E a/B$ and use
$r=B-\alpha a$ for the gain in bits. Its policy pair satisfies
$$
 \begin{aligned}
 u_0-u
   &=\frac{1/2-p}{(1-\alpha/2)(1-\alpha p)}
     \ge\frac1{680m},\\
 z&=\frac{\mathbb E e}{\mathbb E r}
    \le\frac1{340m^2(1-\alpha/2)}<\frac1{60m^2}.
 \end{aligned}
$$
Take $m=\lceil \rho^{-1/2}\rceil$ to obtain the left side of (1),
and $m=\lceil 24(1+\gamma)\rceil$ to bound $V(\gamma)\le u+\gamma z$.
The latter choice makes the penalty term less than half the displayed
lower bound on the saving. Equivalently for a penalty $t$ per exception
in the mean-up-count problem, $m=\lceil4(1+t)\rceil$ gives
$\inf_B \mathbb E A_B^t/B\le1/2-\Omega(1/(1+t))$.

This proof uses the freedom to select an exception after comparing
candidate words. It does not prescribe a policy that must execute
each operation without seeing the rest of the block.
