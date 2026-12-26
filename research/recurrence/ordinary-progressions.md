# Timed ordinary descent in sparse arithmetic progressions

These are estimates on the **ordinary** Collatz trajectory. They also
control the exceptions in a relaxed policy that follows it for a long
prefix. We transfer the bounds of [the ordinary clock proof](../audit/timed.md)
to every odd-step progression of a certain size. The step can be an
arbitrarily large power of 3 relative to the number of terms, subject
to a fixed power bound.

## 1. Statement

Use the setting of [the conditional speed theorem](progressions.md).
Fix a finite set of primes $S$ including 2 and 3, and $0<\delta<1$.
Take
$$
 n=M y+d,\quad H\le y<2H,\quad L=\log_2(MH),\quad
 H\ge 2^{\delta L},\quad 0\le d<2M,                              \tag{1}
$$
where $M,H,d$ are fixed integers with $H>0$ and **$M$ odd, positive**.
The part of $M$ supported on primes outside $S$ is at most $H^{1-\delta}$.
Take $y$ uniformly among the indicated integers. Allowing
$d<2M$ instead of $d<M$ changes none of the residue estimates,
which allow an arbitrary additive translation.

Let $C$ denote ordinary Collatz counting each operation separately.
Write $c=3/\ln(4/3)$, fix $\epsilon>0$, and use one function $f$ from
the table. For threshold $Z\ge 3$ put $z=\ln Z$.

| $f(u)$ | $T=T(z)$ |
| --- | --- |
| $\ln(2+u)$ | $(\ln z)^2$ |
| $u^\theta$ for fixed $0<\theta<1/2$ | $z^{4\theta/(1+2\theta)}$ |
| $\sqrt u$ | $z$ |

**Theorem.** Uniformly under (1),
$$
 \Pr\!\left(\min_{0\le j\le c\ln n+\epsilon\sqrt{\ln n}\,f(\ln n)}
                   C^j(n)>Z\right)\ll\exp(-c_1 T) .             \tag{2}
$$
The positive constants may depend on $S,\delta,\epsilon,f$.
For $\epsilon\le10^{-4}$ the supremum over these progressions has
negative logarithm $\asymp T$ as $Z\to\infty$. This follows from
(2) and the examples with $M=1$ in [the clock proof](../audit/timed.md)
(choose their scale $X$ rounded up to an integer before the
parity count, which does not change any asymptotics).

In particular for every fixed $A>0$, over **every** residue class
modulo $3^k$ with $3^k\le H^A$, a uniform list of $H$ inputs as in
(1) has an ordinary minimum with a uniform power tail through
$(c+\epsilon)\ln n$ steps. Appending a shortest relaxed suffix from
such a minimum gives a relaxed path with all exceptions confined to
that suffix and with the exponential moment of a small positive
multiple of the square root of its length bounded uniformly, by
the quadratic bound.

There is also a consequence for any prescribed binary suffix. Allow
even $M$, $0\le d<M$ in (1) with all other conditions unchanged,
and put $B=v_2(M)$. The first $B$ ordinary halvings entail a fixed
number $a$ of upward operations. The resulting state is
$$
       x=(3^a M/2^B)y+d',\qquad 0\le d'<2(3^a M/2^B).
$$
Indeed after subtracting $3^a d/2^B$ the remaining constant term
is at most $\sum_{i=1}^a3^{a-i}$ by the affine formula.
The new modulus is odd, its part outside $S$ does not increase,
and $\log_2((3^a M/2^B)H)\le\alpha L$ with $\alpha=\log_2 3$.
Thus (2) holds for $x$ with $\delta/\alpha$ in the hypotheses.
For the original input it holds with deadline
$$
                 B+a+c\ln x+\epsilon\sqrt{\ln x}\,f(\ln x).
$$

The proof uses [the arithmetic test (3)](progressions.md#a-uniform-residue-test),
the [ordinary family estimate](merge.md), the
[three-trajectory argument](triple.md), and [the clock estimate on
all integers](../audit/timed.md). In particular it uses the $S$-adic
Subspace Theorem and, through the latter estimate, Tao's Fourier input.
No argument about ordinary dynamics here uses the relaxed covering
or concludes ordinary convergence.

## 2. Residue tests and fractional parts

Use binary log gains $r=b-\alpha a$ after $a$ ups and $b$ halvings.
Write $\beta=1-\alpha/2>1/5$. The state after this prefix is
$$
             x=3^a n/2^b+W,\qquad
             W=\tfrac13\sum_{\text{ups}} 2^{r'-r},              \tag{3}
$$
where $r'$ is the gain just before each up. Its physical elapsed time is
$$
         b+a=c(\ln2)r+(1+c\ln3)(a-b/2).                       \tag{4}
$$
One shortcut step means the ordinary segment ending at the next
halving. In (3), $a,b$ will always be $O(L)$.

Fix a small constant $\chi>0$, for instance $\chi=\delta^2/10000$.
The following family form of the arithmetic test will be useful.
Fix deterministic $a_0,b=O(L)$ and integer $1\le h\le2\chi L$ with
$r_0+h\le L$ where $r_0=b-\alpha a_0$. For initial exponents
$a\in[a_0,a_0+w]$ consider **all** integers
$$
                  x=3^a n/2^b+W,\qquad 0\le W\le D             \tag{5}
$$
with $D$ fixed and $0\le w\le 4\sqrt h$. Put
$$
 j=\min(b,\lceil\alpha w\rceil+1),\quad
 \lfloor 3^{a_0} n/2^{b-j}\rfloor=2^j U+v,\quad
 0\le v<2^j,\qquad \omega=v/2^j.
$$
Then all states (5) belong to the larger list
$$
            3^{a-a_0}(U+\omega)+W',\qquad 0\le W'\le D+1,
                                                                      \tag{6}
$$
taking every $W'$ making the expression integral. The error of
truncation is zero when $j=b$ and below 1 otherwise. The joint
probability of each $(U\bmod 2^h,v)$ is $O(2^{-h-j})$ by the
arithmetic test, with horizon $h+j$ and halving count $b-j$.
Indeed $h+j\le(\delta^2/10)L$ for large $L$ and
$(r_0-j)+(h+j)\le L$.

Hence any bad event through $h$ shortcuts for (6) with probability
$\le p$ under unbiased bits $U$ uniformly at each fixed $v$ has
probability $O(p)$ for these states in this experiment. This applies
also to coalescence requiring equality of current exponents including
the initial ones, since such equality together with equality of
the states is unaffected by changing $U$ by a multiple of $2^h$.
A deterministic grid in (6) can choose one start for each of its
exponents, for example by rounding up. Its state differs from
$3^a n/2^b$ by at most 1.

## 3. Scales with $L\le\exp(\eta T)$

Here $\eta>0$ will be chosen sufficiently small. Assume $Z$ large
and $n>Z$, so $L\ge z/(2\ln2)$. We use the elementary bound
$$
                     \sqrt{LT}\ll z+\sqrt L\,f(L)              \tag{7}
$$
as in [the clock proof](../audit/timed.md). At an ordinary gain
record $r$ with $O(L)$ previous steps the offset $W$ in (3) is
$O(L)$. Put $s=L-r$. While $s>z/(2\ln2)$, test
$h=\lfloor\chi s\rfloor$ subsequent shortcuts, requiring the local
up count $p_j$ through every $j\le h$ to satisfy
$$
                        |p_j-j/2|\le\gamma\sqrt{sT}.           \tag{8}
$$
Here $\gamma$ is fixed sufficiently small. A record includes the
initial point, so $0\le r\le L$ for tested positions. For each fixed
pair $a,b$ and fixed integer shift by $O(L)$ from
$\lfloor3^a n/2^b\rfloor$, the failure probability is at most
$O(\exp(-c_2\gamma^2 T))$ by the arithmetic test and the maximal
exponential bound for a fair walk. Indeed through $h$ shortcuts the
parities are independent fair bits under uniform low $h$ bits.
By a union bound over counts and shifts, any failure costs at most
$O(L^3\exp(-c_2\gamma^2 T))$ for fixed limits on the counts.
This suffices for (2) after choosing $\eta$ small in terms of
$\gamma$.

Use the first passage to an additional gain $\beta h/2$, or to
$r=L-z/(2\ln2)$ if nearer. This occurs by $h$ since $T\le z$,
$h\asymp_\chi s$ and $\gamma$ is small in terms of $\chi$.
Each new starting point is a record and the successive $s$ decrease
geometrically until the final crossing. Thus all counts are indeed
$O_\chi(L)$, and summing (8) gives $|a-b/2|\ll_\chi\gamma\sqrt{LT}$
at the end. The final gain exceeds the required threshold by at
most 1, and by (3) the state is $O(\sqrt Z+L)\le Z$ since
$L\le\exp(\eta T)$ with $\eta<1/2$. By (4) the clock through this
visit is at most
$$
            c\ln n-cz/2+O_\chi(\gamma\sqrt{LT})+O(1).
$$
By (7) this is within the deadline for $\gamma$ sufficiently small.
This fixes $\gamma$ and then $\eta$ in the asserted order.

## 4. Large scales and the approach to a dense interval

Now assume $L>\exp(\eta T)$ and take $Z$ sufficiently large. Thus
$T\ll_\eta\ln L$ and $z=o(L)$, by the table. Put
$$
     h=\lfloor\chi L\rfloor,\quad D=1000,\qquad
     K=\lceil100/\chi\rceil .
$$
For each fixed $0\le b\le10L$ consider all nonnegative integral
$a$ with
$$
 |a-b/2|\le K\sqrt{LT},\qquad 0\le r\le L-\delta L/2.          \tag{9}
$$
Test (5) with offsets up to $D$. Require (8) for all these states
with $s=L$, $\gamma=1$ and the same $h$ as here. This is a test on
all states, including unreachable ones.

For each $b$ the probability of failure is $O_\delta(e^{-c_3 T})$.
To see this, split the possible $a$ into $O_\delta(1+\sqrt T)$
integer intervals of width at most $\sqrt h$. Apply the family
reduction (6) and the [ordinary family estimate (3)](merge.md#ordinary-trajectories-from-a-family-of-starts)
to each, absorbing the polynomial factor into the exponential.
Thus except on probability $O_\delta(e^{-c_3T})$, the initial test
passes and fewer than $h/1000$ times $b$ fail. This uses Markov's
inequality on the total number, and includes no conditioning on
which positions will occur.

For the final group of marks we shall also need the following test.
Use only states in (9) with
$$
                     L-3\delta L/4\le r\le L-\delta L/2 .      \tag{10}
$$
Call such a state acceptable if its ordinary continuation visits
$[1,Z]$ by **combined** elapsed time (including $a+b$)
$$
                        c\ln n+\epsilon\sqrt{\ln n}\,f(\ln n).
$$
In Section 5 we prove that for each fixed $b$, the probability of
any unacceptable state in (5), (9), (10) is $O_\delta(e^{-c_4 T})$.
Here and below the implicit constants can also depend on the fixed
theorem parameters. Again, except for an exponentially small
probability in $T$, fewer than $h/1000$ times fail.

Assume both bounds on the number of failed times. Starting from
the initial point, keep a record satisfying (9), $W\le D$ and with
both tests passing. Stop when $r\ge L-3\delta L/4$. To obtain the
next record if needed, use the first passages to even integer
additional gains in $[h/10,3h/20]$ in the next $h$ shortcuts.
These occur since the first test gives gain
$\beta h+O(\sqrt{LT})>3h/20$ for large $L$. They give at least
$h/50$ distinct marks, since each gain increase is at most one.
At these marks the entering offset has been reduced below 1.
The sum of the new offset contributions over the marks is at most
$2h/3$. Indeed each of at most $h$ new ups contributes at most
$1/3$ at the first subsequent mark and decreases at least
geometrically by a factor $1/2$ thereafter, by (3). Thus more
than $h/100$ marks satisfy $W\le D$. One can choose one with
neither test failing.

All candidate marks lie in the tested ranges. Each stage increases
$r$ by at least $h/10$ and at most $3h/20+1$, so before stopping
the number of stages is less than $K$ and even the last candidates
have $r\le L-\delta L/2$. The first test bounds each change of
$a-b/2$ by $\sqrt{LT}$, proving (9) inductively. The identity
$r=\beta b-\alpha(a-b/2)$ then gives $b\le10L$ for large $L$.
Thus the procedure reaches a mark satisfying (10) whose continuation
finishes within the required clock, proving (2) once the final
test bound is established.

## 5. The final test

Fix $b$ and split the exponents in (9), (10) into $O_\delta(1+\sqrt T)$
intervals of length $k=\lfloor\sqrt h\rfloor$, extending the last
to the right if necessary. Start each interval at an exponent
satisfying (9), (10). Thus throughout the enlargements
$$
         L-4\delta L/5\le r\le L-\delta L/2,\qquad
                   |a-b/2|\le (K+1)\sqrt{LT}.                 \tag{11}
$$
Apply (6) to each interval and use the [grid theorem](triple.md)
on this list. Use a deterministic grid including the endpoints
with $O(1/\rho)$ exponents and spacing at most
$\lceil\rho\sqrt h\rceil$, where $\rho=\exp(-\nu T)$ with
a fixed $\nu>0$ small enough that $h^{-1/8}\le\rho\le1/16$.
This is possible since $L>\exp(\eta T)$. Use the representative
rounded up in (6). Except with probability $O_D(\rho\ln(1/\rho))$
per interval every tested start has coalesced by $h$ shortcuts with
one of these grid trajectories. The arithmetic transfer in Section 2
applies to this test on the entire list jointly within each interval.

Consider now a single grid exponent $a'$ and its representative $x'$.
Write $r'=b-\alpha a'$ and $Y=2^{L-r'}$. By the rounding bound
$$
       |x'-n2^{-r'}|\le1,\qquad
       Y/2\le x'\le4Y,\qquad
       M2^{-r'}=Y/H\le 2^{-\delta L/5}.
$$
The last inequality follows from (11) and $H\ge2^{\delta L}$.
Consequently every integer in this range has probability $O(1/Y)$
of being $x'$, since the unrounded values have spacing $Y/H\le1$.
This is where the progression has become dense enough for the
ordinary clock theorem on all integers. It applies **directly** to
a fixed grid representative, with no conditioning on coalescence.

In particular by [the clock proof](../audit/timed.md), except
with probability $O(e^{-c_5 T})$, $x'$ visits $[1,Z]$ within
$$
              c\ln x'+(\epsilon/2)\sqrt{\ln x'}\,f(\ln x')
$$
operations. This visit is after its first $h$ shortcuts since
$x'2^{-h}> Z$ for large $L$ by (11), $\chi<\delta/4$ and $z=o(L)$.
At coalescence the two trajectories agree in state and cumulative
up count, including the representatives' initial counts. Therefore
for every tested start coalesced with this representative the
combined time to the grid trajectory's visit is at most
$$
 \begin{aligned}
 b+a'+c\ln x'+(\epsilon/2)\sqrt{\ln x'}\,f(\ln x')
 &\le c\ln n+O_\delta(\sqrt{LT})
           +(\epsilon/2)\sqrt{\ln n}\,f(\ln n)\\
 &\le c\ln n+\epsilon\sqrt{\ln n}\,f(\ln n).
 \end{aligned}
$$
Here use (4), $\ln x'=\ln n-r'\ln2+O(1)$ and
$\sqrt T=o(f(\ln n))$, since $T\ll_\eta\ln L$.
Take $\nu<c_5/2$. The union over all grid representatives and
intervals, with the failed coalescences included, now costs
$O_\delta(\exp(-c_4 T))$ for some $c_4>0$. This completes the proof.

## Context

For related results on translated intervals and fixed residue classes see
[rStation 191](https://rstation.ai/problems/collatz/papers/191),
[rStation 424](https://rstation.ai/problems/collatz/papers/424), and the
references in [the base clock proof](../audit/timed.md) and
[the pair estimate](merge.md#related-work). The point here is the
uniformity even with moduli growing like a high power of the sample
size, under the stated restriction on prime factors. We have not
established priority.

