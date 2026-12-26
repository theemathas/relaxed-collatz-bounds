# Uniform comparison of optimal counts under every exception cap

Write $\alpha=\log_2 3$. A word has $a$ ups, $b$ halvings and $e$
exceptions (ups on even inputs). Allow any fixed cap $E\ge0$ or no
cap. For positive integers $n,w$ assume at least one path fits.
Let $T_E(n,w)$ be the least length and put
$$
                 P_E(n,w)=\min (2a-b),\qquad L=\log_2(n/w),
$$
using the same cap. We allow empty paths. This sign convention for
$P$ is opposite to the charge studied on **ordinary** orbits by
[Nikzad, Frinkle and Bagherzadeh](https://hexagonmath.org/pdf/2611.00033).
The obstruction at [17895](sharp.md) concerns $P_\infty(17895,1)>0$.

**Theorem.** Uniformly in both endpoints **and** in the cap,
$$
 0\le T_E(n,w)-\frac{3L+(1+\alpha)P_E(n,w)}{2-\alpha}\le C.    \tag{1}
$$
More generally, choose any **simple** optimizer, under this cap,
of length, number of ups, number of halvings or $2a-b$. Its two
counts each differ by at most an absolute constant from the
respective minima. If a simple
minimizer of $2a-b$ has sufficiently large minimum state, it
minimizes all four quantities simultaneously.

In particular, finding a simple path of minimum $2a-b$ loses only a
bounded additive number of steps even if the cap is zero. The theorem
does not bound the work of finding it or assert feasibility at that cap.
The simplicity condition on optimizers matters. The loop $UDD$ at 1
has zero charge and no exceptions.

## 1. Product and a sparsity bound

For any word with the specified endpoints put
$$
    D=\sum_{\text{ups from }x}\log_2(1+1/(3x)).
$$
Multiplying the growth factors gives
$$
 b=L+\alpha a+D,\qquad
 (2-\alpha)(a+b)=3L+(1+\alpha)(2a-b)+3D.                    \tag{2}
$$
Every closed word has $b\le 2a$ since each up has growth at most
4. Thus deleting repeated-state loops cannot increase any of the
four objectives or the exception count. Existence of a minimum for
$2a-b$ also follows directly from $b\le L+2a$.

**Sparsity lemma.** There is an absolute $\delta>0$ such that every
simple optimizer as above visits $[Y,2Y)$ at most $O(Y^{1-\delta})$
times for every dyadic $Y\ge2$. The same estimate holds for a simple
path minimizing the number of exceptions irrespective of length.

Take the segment from the first to the last visit to this interval,
if nonempty. By the [quadratic pair bound](../../LEAN.md#targets-coprime-to-three)
there is a replacement of length at most $K(1+\log_2 Y)^2$ for
some absolute $K$. If the last state is divisible by 3, the original
segment itself consists entirely of halvings.

Suppose the segment spends more than $K(1+\log_2 Y)^2$ exceptions.
Then the replacement fits the cap, including the unchanged pieces
of the path, and strictly improves an exception minimum if that is
the objective. For the other objectives its corresponding cost is
at most $2K(1+\log_2 Y)^2$. Thus local optimality gives a bound
$O((1+\log_2 Y)^2)$ on the segment length as well. Indeed if the
counts on the segment are $i,j$ then
$$
           \alpha i-1\le j\le 2+i\log_2(7/2)
$$
since both endpoints are in the same octave and at most one up can
start at 1. In particular $2i-j\ge (2-\log_2(7/2))i-2$.

It remains to handle a segment spending at most $K(1+\log_2 Y)^2$
exceptions. Put $h=\log_2 Y$. Discard visits within $2h$ operations
of the end or preceding an exception by at most $2h$ operations
(including that exception's input). This costs $O((1+h)^3)$ visits.
From every remaining visit the next $h$ ordinary shortcuts, each
ending in a halving, occur on the segment.

Among all $Y$ integers of this octave their $h$ shortcut parity bits
are uniform. Indeed after fixing the first $j$ bits the translated
starts differing by $2^j$ give states differing by $3^k$ for some $k\ge0$, so the next bit splits
equally. By binomial concentration only $O(Y^{1-\delta_1})$ starts
for some $\delta_1>0$ have more than $0.55h$ odd bits. With $k\le
0.55h$ odd bits the endpoint is at most
$$
       2Y\,3^k/2^h+\sum_{i=0}^{k-1}3^i
           \le 3 Y^{0.55\alpha}.
$$
These small states occur at most once each by simplicity. Each can
account for at most $2h$ starting positions by the time bound.
Since $0.55\alpha<1$, this proves the sparsity lemma.

The ordinary case has precedents, including the discussion by
[Pulowski and Heraiwa](https://mathoverflow.net/questions/513539/is-it-known-that-a-divergent-collatz-trajectory-must-have-summable-reciprocals)
and the sharper explicit ordinary bounds in the paper cited above.
What permits a bound independent of the number of exceptions here
is the replacement on each octave. Simply summing an ordinary bound
over all exception-free stretches would lose this uniformity.

## 2. Consequences

If the minimum on one of these simple paths is $m$, summing over
dyadic intervals gives
$$
      \sum_{x\text{ visited}}1/x\ll m^{-\delta},
                  \qquad 0\le D\ll m^{-\delta}.              \tag{3}
$$
Include 1 separately if necessary. Equations (2) and (3) on a
simple charge minimizer prove the upper bound in (1). Nonnegativity
of $D$ on any path proves the lower bound.

Indeed each objective can be written $u a+v L+z D$ with $u>0$
and fixed real coefficients. On a simple optimizer compare with
a simple minimizer of $a$, using (3) on both. This bounds the
difference in $a$ and hence in $b$.

For the last assertion use the form
$$
 a=\frac{P+L+D}{2-\alpha},\qquad b=2a-P,
$$
where $P$ is the charge of the path. Both counts increase with $P$
and $D$ at fixed $L$. On a simple charge minimizer with large $m$
the contribution of $D$ to each count is less than one by (3).
No competing word can improve either integral count.

## 3. The eventual value of the finite problems

For $w=1$ write $P=P_E(n,1)$, or $+\infty$ if no solution fits.
Let $A_{B,E}(n)$ be the minimum ups through $B$ halvings, without
a condition on the final state. Define $G_{q,E}(n)$ as in
[the safety formulation](safety.md), maximizing $2^b y$ through
$q$ ups and any number $b$ of halvings ending at $y$, always
enforcing the cap. These are finite optimizations. Ordinary moves
suffice to perform the prescribed number of operations of either
type. For the first problem no more than $B$ ups need be tried.
For the second, $2^b\le4^q n$.

If $P$ is finite then for all sufficiently large $B,q$,
$$
          A_{B,E}(n)=\left\lceil (B+P)/2\right\rceil,
           \qquad G_{q,E}(n)/4^q=2^{-P}.                      \tag{4}
$$
If $P$ is infinite then for all $B,q$,
$$
       A_{B,E}(n)\ge\frac{B-\log_2 n}{\log_2(7/2)},\qquad
                       G_{q,E}(n)/4^q\le n(7/8)^q.            \tag{5}
$$
Thus the former sequence detects feasibility by a strict change of
asymptotic slope and the latter by positivity of its limit.

Indeed any path that visits 1 incurs charge at least $P$ up to
that point, and the remaining charge is nonnegative since it starts
at 1 and ends at a positive integer. Also $2^b y/4^q$ is unchanged
by halving and nonincreasing at ups. A charge minimizer padded
by copies of $UDD$ at 1 meets both bounds in (4), cutting the last
loop after its first halving if necessary in the first problem.
Paths avoiding 1 have growth factor at most $7/2$ at each up,
giving exactly the bounds in (5) for such paths. These become
strictly worse than (4) at large indices. When finite, the indices
needed in (4) are $O(1+T_E(n,1))$ by (1), the simple optimizer
comparison and $L\le T_E(n,1)$.

Unconditionally the sequence $G_{q,E}(n)/4^q$ is nonincreasing,
and for a **finite** value of $P$ one can recover it from the
eventual charge by
$$
        P=\liminf_{B\to\infty}(2A_{B,E}(n)-B).
$$
This last formula also holds with infinite values by (5). These
limit criteria give no finite test for failure in ordinary Collatz.
See [the progression application](prefix.md) for consequences of
the strict slope gap.
