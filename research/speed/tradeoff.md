# The typical tradeoff between length and exceptions

This extends [the limiting speed argument](proof.md). The results
include a two-sided way to approximate the constant there, a limit
for every fixed positive budget of exceptions per bit, and continuity
at zero budget. The hypotheses and trust
boundary for the restart lemma and quadratic theorem are as in that
proof. These extensions are mathematical arguments outside Lean.

Write $\alpha=\log_2 3$, $L=\log_2 n$. Let a word have $a$ ups, $b$
halvings, $e$ applications of $U$ to an even input, and gain
$r=b-\alpha a$. In particular
$$
                    a+b=r+(1+\alpha)a.                       \tag{1}
$$

## 1. The limiting curve

A finite policy chooses, from the first $b$ bits, a legal word ending
at the $b$th halving. Here $b\ge1$ is fixed and the policy may be any
function on those residues. The counts $a,e$ are then determined by
the same bits. Indeed parity just before each operation up to the last
halving is known. Take expectations on uniform residues. Retain policies
with $\mathbb E r>0$ and form the pairs
$$
              (u,z)=(\mathbb E a,\mathbb E e)/\mathbb E r .
$$
Let $\mathcal K$ be the closed convex hull of the pairs plus the
nonnegative quadrant, with closure taken after addition. Define
$$
 V(\gamma)=\inf_{(u,z)\in\mathcal K}(u+\gamma z),\qquad
 f(\rho)=\min\{u:(u,\rho)\in\mathcal K\}
        =\sup_{\gamma\ge0}(V(\gamma)-\gamma\rho).               \tag{2}
$$
The minimum is finite since the ordinary one-bit policy gives
$(u_0,0)$ with $u_0=1/(2-\alpha)$. The equality follows from separation
of a point below the graph from $\mathcal K$. The separating normal
can be taken nonnegative by upward closure, and the first component
must be positive since $(u_0,0)\in\mathcal K$. One can restrict the
supremum to rational $\gamma$ by continuity. In computing $V$ one can
restrict to $u\le u_0$ and to actual policy pairs with $z\le u$, using
the ordinary policy as a competitor. Thus $V$ is $u_0$-Lipschitz.

For $\rho>0$ let $\tau_\rho(n)$ be the least length to 1 using at
most $\lfloor\rho L\rfloor$ exceptions, with value $+\infty$ if
necessary. For $\gamma\ge0$ let $W_\gamma(n)$ be the minimum of
length plus $(1+\alpha)\gamma$ times the number of exceptions.

**Theorem.** In natural density,
$$
 \frac{\tau_\rho(n)}L\longrightarrow 1+(1+\alpha)f(\rho),
 \qquad
 \frac{W_\gamma(n)}L\longrightarrow 1+(1+\alpha)V(\gamma).      \tag{3}
$$
For a fixed positive tolerance each lower failure count up to $N$
is $O(N^{1-c})$ and each upper failure count is
$O(N\exp(-c'\sqrt{\ln N}))$, with constants allowed to depend on
the parameters and tolerance. The functions $V$ and $f$ at nonnegative
rational arguments are computable in the sense of arbitrarily tight
rigorous enclosures. In particular
$$
 f(0)=u_0,\qquad f(\rho)\to u_0\ (\rho\downarrow0),\qquad
 V(0)=\frac{\mu}{1-\alpha\mu}.
$$
The last identity follows directly by minimizing the mean number
of ups for each $b$. There is no assertion of (3) at a hard budget
of zero exceptions. That would concern ordinary Collatz.

## 2. Exponentially unlikely early gain

For each fixed $\gamma\ge0$ and $0<v_0<V(\gamma)$ an unbiased start
has probability $O(e^{-c H})$ of admitting a path to a record of gain
at least $H$ using
$$
                         a+\gamma e\le v_0 H .                 \tag{4}
$$
To keep the event finite one may stop at the first crossing, which
preserves the inequality. Here are the details adapting the speed proof.

For $t\ge0$ write $A_b^t$ for the minimum of $a+t e$ through $b$
halvings. The proof of Section 1 of [the speed note](proof.md)
is unchanged, with limit $\mu_t=\inf_b\mathbb E A_b^t/b$.
In particular the uniform-in-$b$ estimate (3) of that note holds with
$A_b^t,\mu_t$ since these minima are nondecreasing along horizons,
bounded by $b$ by the ordinary policy, and have the same concatenation
property.

Take $v_0<v<v'<V(\gamma)$, $p=v'/(1+\alpha v')$ and
$t=\gamma/(1+\alpha v')$. Then $p<\mu_t$. Indeed
$$
       (1+\alpha v')(a+te-pb)=a+\gamma e-v'r .
$$
If $\mathbb E a/b$ is at least $(p+1/\alpha)/2$, the mean left
side divided by $b$ is uniformly positive. Otherwise $\mathbb E r/b$
is bounded below by a positive constant and the right side has mean
at least $(V(\gamma)-v')\mathbb E r$. This proves the strict claim.

Use the block estimate in Section 4 of the speed note with up cutoff
replaced by $(a_e-a_s)+\gamma(e_e-e_s)\le vh$, where the subscripts
denote cumulative counts at the end and the start. Choose $\eta$ so
small that
$$
        \frac{v+2(1+\gamma)\eta}{1-2\eta}<v' .
$$
The bounds on the plain up counts, the sparse case and the selection of
active starts are unchanged. When restarting through one of the two
targets, at most $51+w$ extra ups and hence at most $51+w$ extra
exceptions are introduced beyond the original block counts. The
candidate from the shifted integer thus has counts $A',B',E'$ with
$$
       A'+\gamma E'\le vh+(1+\gamma)(51+w)
       \le v'(B'-\alpha A'),\qquad A'+t E'\le p B'
$$
for large $h$. The same $o(1)$ conditional probability follows by
the just-proved uniform estimate and counting selected starts.

Finally use Section 5 there, marking first passages to $jh$ up
to $\lfloor H/h\rfloor h$ and budgeting $v_0 H$ total charge
$a+\gamma e$. The bound on the number of blocks above cutoff uses
additivity of this charge, and all estimates on cumulative counts and
offsets hold by $a\le a+\gamma e$. This gives (4).

## 3. Transfer and attainment of policy pairs

For a lower bound on $W_\gamma$ fix $0<v_0<V(\gamma)$, take a band
$[N,2N)$, $L_0=\log_2 N$, and follow an arbitrary solution of
$O(L_0)$ operations, the only ones requiring a lower bound. Mark
stages at records of additional gain at least $H=\xi L_0$, stopping
once the cumulative gain reaches $(1-\beta)L_0$, for small fixed
$\beta>0$ and still smaller $\xi>0$. The final solution gain is
at least $L_0$. At stage starts $y\ge N^\beta$. A bad stage of charge
$\le v_0 H$ is detected within $\lceil(1+\alpha v_0)H+1\rceil$
bits by first passage. Take $\xi$ small enough that the entire periods
fit in the relevant dyadic bands. By (4) and [record transfer](proof.md#6-from-unbiased-residues-to-actual-integers),
outside $O(N^{1-c})$ original inputs every completed stage costs
more than $v_0 H$, in charge, while gaining at most $H+1$.
This proves the desired lower bound on $W_\gamma$ by (1) on letting
$\beta$ shrink and $v_0$ increase to $V(\gamma)$ for the fixed tolerance.
By (2), choosing one suitable $\gamma$ and subtracting
$(1+\alpha)\gamma\rho L$ gives the hard-budget lower bound.

For the upper bounds consider a fixed finite policy giving $(u,z)$.
Repeat it independently on successive blocks for an unbiased input.
At a current integer $y$ of bit index $s=\lfloor\log_2 y\rfloor$,
use $\lfloor s/(2b)\rfloor$ blocks, where $b$ is the policy length
in halvings. Except on a fraction $O(e^{-c s})$ of this dyadic band,
the total gain $g$ is at least $c' s$ and the up and exception counts
are at most $(u+\epsilon)g,(z+\epsilon)g$, by concentration of sums
of independent bounded vectors for any fixed $\epsilon>0$. The test
uses only the first $\lfloor s/2\rfloor$ bits. Truncate the word at
the first occurrence of its maximum gain. This increases or preserves
the gain and can only lower the counts. Use this stage down to bit
index $\zeta\sqrt{L_0}$ as in [the speed proof](proof.md#6-from-unbiased-residues-to-actual-integers).
The same record accounting gives total gain at most $L_0+2$ through
the stages, for all but $O(N\exp(-c\sqrt{L_0}))$ starts. Indeed the
total length is bounded by a constant times the gain, and each stage
multiplies the cumulative ratio by at most $\sqrt y$. Finishing
by the quadratic theorem costs $O(\zeta^2 L_0)$ further operations,
also bounding further exceptions. Thus $(u,z)$ is achievable up to
any fixed tolerance in counts per bit.

Concatenating two policies combines their pairs with weights proportional
to the two expected gains. Taking appropriate repetition numbers gives
arbitrary convex combinations to any precision. This proves the upper
bound on $W_\gamma$. For $\rho>0$, approximate $(f(\rho),\rho)$ from
(2) and mix with an arbitrarily small positive weight of the ordinary
policy to ensure strict slack in the exception budget. This absorbs
the finishing cost and the integer rounding, giving the upper bound
on $\tau_\rho$. Dyadic summation gives (3).

## 4. Continuity at zero

In fact for $0<\rho<1/4$,
$$
              0\le u_0-f(\rho)\ll\sqrt{\rho\ln(1/\rho)}.      \tag{5}
$$
Consider a policy with pair $(u,z)$, $z\le2\rho$. Repeat on unbiased
bits to an arbitrarily large horizon $B$ divisible by its block size.
Then $a/B$ converges in probability to $q=u/(1+\alpha u)$ and $e/B$
to $z/(1+\alpha u)\le2\rho$. For large $B$ a set of probability tending
to one therefore has $e\le 3\rho B$.

For a prescribed vector of exceptions per halving, the parity of the
state starting each segment is an independent fair bit, by the odd
multiplier on the remaining input. The up count in the segment is
that bit plus twice the prescribed number, since $U$ flips parity.
There are $\binom{B+\lfloor3\rho B\rfloor}{B}$ choices of vector.
For $s>0$ the probability of *any* such vector giving
$a/B\le1/2-s$ is at most
$\exp(O(\rho\ln(1/\rho))B-2s^2B)$ by the fair-bit bound and
$\binom{n}{k}\le(en/k)^k$. Hence $q\ge1/2-O(\sqrt{\rho\ln(1/\rho)})$.
The function $q/(1-\alpha q)$ has bounded derivative on $[0,1/2]$,
giving (5) for policy pairs, with larger $q$ harmless. Approximate
convex combinations as before to obtain (5) for $f$. Upward closure
and the ordinary policy now give $f(0)=u_0$.

## 5. Approximating from both sides

Upper bounds for $V(\gamma)$ come by enumerating policies.
Here is a complementary lower certificate. For $h\ge2$ integral and
$a,b,e$ nonnegative integers with $e\le a$ and
$h-1\le b-\alpha a\le h+1$, let $P_{a,b,e}$ be the probability of
a legal word with those counts ending at a strict ratio record.
It is a finite rational, obtained by enumerating words and residues
modulo $2^b$. For rational $q\ge0$ and rational $t>0$ define
$$
 Z_h(q,t)=\sum_{a,b,e} (1+a)P_{a,b,e}
                \exp(t(qh-a-\gamma e)),                      \tag{6}
$$
summing over the indicated ranges. Each $a$ allows at most three $b$,
and all exponent comparisons reduce to comparisons of integers.
For rational $\gamma,t$ this is a computable real, with tail bounded
by summing $3(1+a)^2\exp(t(qh-a))$. For every rational $q\ge0$,
$$
 q<V(\gamma)\ \Longrightarrow\
 \exists h,t\text{ as above with }Z_h(q,t)<1
 \ \Longrightarrow\ q\le V(\gamma).                           \tag{7}
$$

For the second implication, take the first passages to $jh$,
$j=1,\ldots,m$. Each piece has local gain in $[h-1,h+1]$ and
ends at a local record. For each fixed sequence of triples, its
probability is bounded by $\prod (1+a)P_{a,b,e}$. Indeed, for a
fixed triple, given the low $b$ bits there are at most $1+a$ possible
outputs by the record offset bound, each translated by $3^a$ times
the unused bits. The allowed list shifts as a whole since both counts
and legality are determined by the low bits. Induct using the same
union bound over continuations as in Section 3 of the speed note.
Thus the probability of reaching gain $mh$ with total charge at most
$qmh$ is at most $Z_h(q,t)^m$ by multiplying weights and summing.

If $q>V(\gamma)$ take a finite policy with smaller mean charge per
mean gain. Run a fixed number of repetitions asymptotic to
$(1+\delta)mh/\mathbb E r$, with $\delta>0$ sufficiently small.
By concentration this reaches $mh$ within charge $qmh$ with probability
tending to one, a contradiction. In fact $Z_h(q,t)<1$ implies strict
inequality by continuity in $q$.

Conversely, if $q<V(\gamma)$ fix $q<v<v'<V(\gamma)$. For the terms
with $a+\gamma e\le vh$, (4) at gain $h-1$ and cutoff $v'$ gives
$P_{a,b,e}\ll e^{-c h}$ uniformly for large $h$.
For the other terms with $a\le (v+1)h$ the exponential weight is
at most $\exp(-t(v-q)h)$. The rest are bounded by the geometric
tail already given. Choose a small fixed rational $t>0$ with $tq<c$.
The polynomial factors are harmless and $Z_h(q,t)\to0$, proving (7).

Dovetail the tests for strict upper and lower bounds. These searches
give rigorous arbitrarily short intervals for $V(\gamma)$, starting
with the lower bound zero. For positive rational $\rho$, lower bounds
for $f(\rho)$ follow by (2), and upper bounds from policies with
$z<\rho$ as in Section 3. The endpoint is known by (5). This proves
computability, without a claim of practical running time. In particular
it gives two-sided approximation of $c_*=(1+(1+\alpha)V(0))/\ln 2$,
even though the definition via block averages supplies just one side.
