# Sharp sparse-exception savings on sparse progressions

## Statements

Take $M,H$ positive integers, $0\le d<M$, and
$$
 n=M y+d,\qquad H\le y<2H,\qquad L=\log_2(MH),\qquad B=v_2(M).
$$
Use the same restrictions as in [progressions.md](progressions.md).
Fix $0<\delta<1$ and a finite set of primes $S$ including 2 and 3.
Require $H\ge 2^{\delta L}$ and the part of $M$ outside $S$ to be
at most $H^{1-\delta}$. Sample $y$ uniformly on the indicated
integer interval.

Put
$$
  \alpha=\log_2 3,\quad \beta=1-\alpha/2,\quad c_0=3/(2-\alpha),
                    \quad \kappa=1+\alpha c_0.
$$
Take integer hard exception budgets $E\to\infty$, $E=o(L)$.
As before $\tau_E$ is the shortest total length to 1 with at most
$E$ exceptions, possibly infinite.

**Odd-step result.** If $M$ is odd then
$$
                    \frac{c_0 L-\tau_E(n)}{\sqrt{LE}}
                        \ \longrightarrow\ \frac{\kappa}{\sqrt\beta}
                        \quad\text{in probability}.            \tag{1}
$$
This holds along any progression sequence satisfying the restrictions.
Thus the exact second-order gain from the [octave proof](sharp-lower.md)
persists even with only a small fixed positive proportion of the bits
free. For instance one can take a power of 3 as modulus, with
$3^k\le H^A$ for any fixed $A$.

**Binary suffix result.** For any $M$, let $A=A_B(d)$ be the
least number of upward operations through $B$ halvings, unrestricted
in exceptions. Define
$$
            r_0=B-\alpha A,\qquad U=L-r_0,\qquad T=\sqrt{UE}.
$$
For every fixed $\epsilon>0$,
$$
   \Pr\!\left(\tau_E(n)<B+A+c_0 U
                     -(1+\epsilon)\kappa T/\sqrt\beta\right)
                          \ll_\epsilon e^{-c_\epsilon E}.      \tag{2}
$$
Constants can depend on $S,\delta$. If there is a deterministic
word on the residue $d\bmod 2^B$ through $B$ halvings with
$A+o(T)$ ups and $o(E)$ exceptions, then
$$
         \frac{B+A+c_0 U-\tau_E(n)}{T}
                     \longrightarrow \kappa/\sqrt\beta         \tag{3}
$$
in probability. In (1) and (3) the upper failure probability for
length, at fixed positive tolerance in the displayed ratios, is
$O_\epsilon(\exp(-c_\epsilon\sqrt E))$. We do not assert the extra
prefix condition for every suffix.

Here are examples with $M=2^B$ and $B$ a positive proportion
of $L$, bounded away from $L$ in relative size.

* If $d=0$, the first $B$ halvings alone realize the minimum.
  Thus the typical length through the two leading orders is
  $B+c_0(L-B)-\kappa\sqrt{(L-B)E/\beta}+o_P(\sqrt{LE})$.
* For any fixed $d>0$, $A=B/2+O_d(1)$. Indeed the word also works
  on $d$ and its final value there is at most $4^a d/2^B$ after
  $a$ ups. For the matching prefix follow any fixed path from $d$
  to 1 and use the loop $UDD$, stopping at halving $B$. This uses
  boundedly many exceptions. Since $c_0\beta=3/2$, the length is
  $c_0 L-\kappa\sqrt{(L-\beta B)E/\beta}+o_P(\sqrt{LE})$.
* For $d=M-1$, $A=B/\alpha+O(1)$ by the signed obstruction at
  $-1$ and [the ratio comparison](progressions.md#starting-the-transfer-after-the-forced-bits).
  Thus (2) adds at least $(1+1/\alpha)B+O(1)$ to the ordinary
  benchmark $c_0 L$ before the sparse-budget correction. In
  particular, for any integer cap $e(n)\to\infty$ with
  $e(n)=o(\ln n)$,
  $$
       \limsup_{n\to\infty}\tau_{e(n)}(n)/\ln n
             \ge 3/\ln(4/3)+1/\ln2+1/\ln3 .
  $$
  Take $H=2^{\lceil\eta B\rceil}$ for any fixed $\eta>0$,
  use (2) with the largest budget over this band and then
  let $\eta$ decrease to zero. This bound allows infinity.

The results rely on the [finite Brownian argument](sharp-finite.md),
the [arithmetic test](progressions.md#a-uniform-residue-test), and
for upper bounds the [grid comparison](triple.md) and
[octave upper construction](sharp-upper.md), with their dependencies.
All are outside Lean.

## 1. Lower bound after a prescribed suffix

The issue in extending [the sharp lower proof](sharp-lower.md) is
that the first $B$ steps in the halving clock may leave a large
offset and a nonrecord gain. We introduce additional, progressively
shorter bands near the beginning of the remaining gain. This avoids
charging for the number of possible first records after $B$.

Write $a,b$ for cumulative counts and put
$$
 \begin{aligned}
 r&=b-\alpha a,\qquad R=r-r_0,\qquad D=(b-B)/2-(a-A),\\
 R&=\beta(b-B)+\alpha D,\qquad
 a+b=B+A+c_0 R-\kappa D .                                      \tag{4}
 \end{aligned}
$$
By the exact-budget comparison in the conditional speed proof,
$r_0$ is bounded below and the largest gain through $B$ halvings
is at most $r_0+C$. In particular $\delta L\le U\le L+O(1)$.
At $R\gg T$ all positions necessarily have $b>B$, so that (4)
gives $D\le R/\alpha$ there.

Take $\epsilon>0$ small and set $u=\epsilon\kappa/(4c_0\sqrt\beta)$.
On a path violating (2)'s bound, a gain $R\ge U$ occurs since
the final ratio is at least $n$. Thus at the first crossing of
$R\ge U-uT$ we have
$$
                       D>(1+\epsilon/2)T/\sqrt\beta.
$$
At any earlier record with $D<(1+\epsilon/2)T/\sqrt\beta$, the
remaining cost is less than $c_0(U-R)$ by (4). All counts are
bounded by $C_1 L$ for an absolute $C_1$.

### Bands and tests

Take fixed $\chi=\delta^2/10000$, $\sigma=\chi/100$ and
$J_0=\sigma U$. Use the following bands in the $R$ coordinate.

* Early bands are $[s/2,s]$ with $s=2^{-i}J_0$ for $i\ge0$ down
  to the smallest such $s\ge\lambda T$, where $\lambda>0$ is
  fixed and small in terms of $\epsilon$.
* Later bands are $[U-s,U-(1-\sigma)s]$ with
  $s=(1-\sigma)^{i+1} U$, $i\ge0$, as long as $s\ge uT/2$.
  The first begins at $J_0$.

Let $D_0=1000/\sigma$. For each band and each deterministic
$B\le b\le C_1 L$ test all nonnegative integer $a$ with $R$ in
the band and all integers $x=3^a n/2^b+Z$ with $0\le Z\le D_0$.
Test every continuation from such a state through any positive
integer number $\ell$ of halvings up to $12s$ for early bands
or $12\sigma s$ for later bands. Stop immediately after a halving.
With $p$ its up count and $e\le E$ its exception count,
require the bound
$$
 \ell/2-p\le
   (1+\eta)\sqrt{\ell e}+K_\eta e
   +10\eta\sqrt{s E}
   +C_\eta\sqrt{s\big(1+\ln(U/s)+\ln(1+|D|/\sqrt L)\big)} .   \tag{5}
$$
Here $0<\eta<\sqrt\sigma$ is a small constant chosen later.
The constants may depend on fixed parameters.

Except on probability $O(e^{-c_\eta E})$, **every** band has
fewer than $\sigma s/100$ failed times $b$.
Here are the details, following [the earlier transfer](sharp-lower.md#a-transfer-estimate-retaining-the-leading-constant).
For fixed $b$ bin $a$ by $\lfloor-D/w\rfloor$ with
$w=\lfloor\eta\sqrt s\rfloor$. Round $\ell$ upwards to a horizon
$h=\lceil m\eta^2 s\rceil$ with $m\ge1$ least possible. There
are $O_\eta(1)$ horizons. They satisfy
$$
 w\le\sqrt h,\quad h-\ell\le\eta^2s+1,\qquad
 h\le 13s\text{ or }13\sigma s
$$
for early or later bands respectively. In both cases
$h\le2\chi L$ and $r+h\le L$ throughout the bin.

For a nonempty bin use its least exponent $a_0$ and apply the
[fractional part argument (6)](ordinary-progressions.md#2-residue-tests-and-fractional-parts)
with $j=\min(b-B,\lceil\alpha w\rceil+1)$, writing
$$
       3^{a_0} n/2^{b-j}=m_0+\omega_0,\qquad 0\le\omega_0<1 .
$$
When $j=b-B$, $\omega_0$ is deterministic by the fixed residue,
and $m_0$ has low $h+j$ bits of mass $O(2^{-h-j})$ at each
residue by the arithmetic test. When $j<b-B$, discard
$\omega_0$, with error below one after division by $2^j$ and
multiplication by any $3^{a-a_0}$, and use the same test.
Decomposing $m_0$ into $2^j$ times an integer plus its residue
as there gives precisely the required family with offsets up to
$D_0+1$ and common known fractional term for each residue. In
the first case include $\omega_0/2^j$ in that term. Thus in
either case we may use the unbiased family estimate at a bounded
cost. This takes account of $b-j\ge B$ in the arithmetic test.

Apply [the sharp finite bound (1)](sharp-finite.md), allowing
earlier stopping by its factor-two ordinary extension as in
[the maximal estimate](variable-lower.md#1-a-finite-maximal-estimate).
Rounding the horizon costs at most $3\eta\sqrt{sE}$ in the
leading term. The remaining tolerance includes
$\eta\sqrt E\sqrt h$ and the logarithmic tail term. Thus with
$D_*=(|k|-1)_+ w$ for bin $k$, the failure probability for
fixed bin, budget and horizon is bounded by
$$
 O_\eta\left(e^{-c_\eta E}(s/U)^{10}
                         (1+D_*/\sqrt L)^{-10}\right)
$$
by taking $C_\eta$ large. Sum over budgets, horizons and bins
at cost $O_\eta((E+1)\sqrt{L/s})$. Markov's inequality over $b$
at the stated threshold costs a further factor $O_\delta(L/s)$.
The resulting bounds are summable over both geometric families
of bands since $U\asymp_\delta L$. Absorbing the polynomial in
$E$ proves the claim.

### Assembling marks

Stop at the first gain record at or after the first crossing of
$R\ge J_0$ for which $D\ge(1+\epsilon/2)T/\sqrt\beta$. Denote
its relative gain by $R_*$, so $R_*\le U-uT+1<U$.
Call an early band ready if $D\ge-s$ at the first crossing of
$R\ge s$. In each ready band use first passages to even integer
levels of $R$ in its middle half. At the endpoint crossing, the
total number of operations **after** halving $B$ is at most
$$
                  c_0(s+1)+\kappa s\le 22s ,
$$
by (4) and the cost at least $B+A$ through $B$. Thus, from the
entrance at $s/2$ to the end of the band, at most $22s$ ups
contribute new offset. The entering state offset is $O(L)$ by
the record property and its contribution has decayed below 1
by the marked levels since $s\gg_\lambda\sqrt L$.
New contributions sum over the marks to at most $2\cdot22s/3$
by geometric decay, as in
[the initial band argument](variable-lower.md#3-applying-the-tests-along-a-path).
There are at least $s/8-1$ marks, distinct in $b$, so more than
$\sigma s/100$ have $Z\le D_0$. At least one of these passes
its test. Keep one such mark.

In every full later band ending at or before $R_*$ take the
same kind of mark. There are now at least $\sigma s/4-1$
first passages to even levels in the middle half. At entrance
fewer than $c_0s$ operations remain, by the choice of stopping
record. Thus the same geometric estimate with this bound in
place of $22s$ gives more than $\sigma s/100$ eligible marks
and one passing its test.

Order the early bands by increasing $s$. Discard all of them
through the last one that was not ready, if any, and use the
ordered list of remaining early and full later marks followed by
the stopping record. At the first point of this list
$$
                            D\le 2\lambda T/\alpha .
$$
In fact, if no band failed readiness, use $D\le R/\alpha$ on
the first band. If the last failure was at $s$, then at its
endpoint crossing $D<-s$. The next band ends by $2s$, including
the transition $s=J_0$ to later bands. On any path interval
$\alpha\Delta D\le\Delta R$ by (4), so at the next mark
$D<-s+s/\alpha<0$. If there is no next full band, the same
argument applies at the stopping record, which would contradict
its defining inequality.

For successive points any positive increase of $D$ satisfies (5)
with the band of the earlier point. Indeed the halving difference
is at most the gain difference divided by $\beta$. The gain
difference is at most $3s$ from an early band to the next mark or
stop, and at most $2\sigma s$ from a later one. For early bands
the sharper bound is $2s+1$ since the next band ends by $2s$
and the stop may be in the first later band. Thus the indicated
horizons suffice.

Let $P_+$ be the sum of positive increases on the list. Then
$$
 P_+\ge(1+\epsilon/2)T/\sqrt\beta-2\lambda T/\alpha,\qquad
 |D|\le P_+ +2\lambda T/\alpha
$$
along it, since the final value is positive. The halving and
exception counts of these disjoint segments sum to at most
$U/\beta$ and $E$, respectively, using (4) at the stop.
Thus Cauchy–Schwarz and summation of (5) on the geometric bands give
$$
 P_+\le (1+\eta)T/\sqrt\beta+K_\eta E
   +C_\delta\eta T+
    C'_\eta\sqrt{U\big(1+\ln(1+(P_++2\lambda T/\alpha)/\sqrt L)\big)} .
$$
The coefficient $C_\delta$ is independent of $\eta$.
First this implies $P_+=O_\eta(T)$ using $\ln(1+x)\le x$.
Then the last term is $o_\eta(T)$, and $E=o(T)$ as well.
Taking $\lambda,\eta$ sufficiently small gives a contradiction,
proving (2).

## 2. Upper bound for odd steps

Assume $M$ odd, allowing also $0\le d<2M$ as in the
[ordinary progression proof](ordinary-progressions.md).
The plan is a fixed number of stages, each spending a fixed
proportion of the exceptions. At the end, when the scaled sample
occupies a dense interval, use the sharp octave upper construction.
The deterministic grid permits each stage to start after a mark
selected using any amount of lookahead.

Fix a large integer $m$ and put
$$
   \omega=(1-2\delta/3)/m,\qquad
   h=\lfloor\omega L/\beta\rfloor,\qquad e=\lfloor\omega E\rfloor.
$$
Here $\omega$ is an allocation fraction, unrelated to the
fractional parts of the preceding reduction. Take $m$ so large
that $h\le\chi L$ with $\chi$ as in Section 1. Fix small $\eta>0$
and put $h_0=\lfloor\eta h\rfloor$. We will use $m$ stages, each
through a number of halvings between $h$ and $h+h_0$, each
using at most $e$ exceptions. Use the original saving $D=b/2-a$
and gain $r=b-\alpha a=\beta b+\alpha D$ here, since $B=A=0$.

### One stage from a bounded-offset family

At any fixed $b\le10L$, test every $a\ge0$ integral with
$|D|\le K\sqrt{LE}$ and $0\le r\le L-\delta L/2$, where $K$
is a sufficiently large fixed constant below. Test all starts
$x=3^a n/2^b+Z$ with $0\le Z\le D_0$, using a fixed
$D_0\ge1000/\sigma$, made larger below if needed.
For a small fixed $\xi>0$ and $\eta$ sufficiently small in terms
of $\xi$, we claim that, except on probability
$O(\exp(-c_1\sqrt E))$ for this $b$, **every** such start admits
a continuation with at most $e$ exceptions through $h+h_0$ halvings
having these properties, where saving counts only that continuation.

1. Saving is at most $C_2\sqrt{he}$ throughout.
2. At every halving count from $h$ to $h+h_0$, saving is at
   least $(1-\xi)\sqrt{he}$.

Here $C_2$ can be any sufficiently large absolute constant at
fixed $D_0$. To verify the claim, split the exponents into
$O_\delta(1+\sqrt E)$ intervals of length $k=\lfloor\sqrt{h_0}\rfloor$,
extending the last one to the right if necessary. Use
[the family reduction](ordinary-progressions.md#2-residue-tests-and-fractional-parts)
on each interval with horizon $h+h_0$. It suffices to prove the
corresponding bound on fresh bits for each enlarged family at
offset bound $D_0+1$.

Property 1 holds for **all** continuations with this budget except
on probability $O(e^{-c e})$ by [the finite maximal estimate](variable-lower.md#1-a-finite-maximal-estimate),
with constants adjusted to the offset bound. For Property 2 on
a single start take $h_0$ ordinary shortcuts, optimize through
the next $h-h_0$ halvings with budget $e$, then use $h_0$ ordinary
shortcuts. The two ordinary parts have maximal absolute savings
at most $(\xi/10)\sqrt{he}$ except with probability
$O_\xi(e^{-c_\xi e})$ by the fair-bit maximal inequality.
The middle optimization saves at least
$(1-\xi/4)\sqrt{(h-h_0)e}$ except on the same order of probability
by [the sharp finite bound (2)](sharp-finite.md).
Freshness at each boundary follows from the odd multiplier rule
using only the allocated bits for each piece.

When $\sqrt E\ge C_3\ln L$ for a large fixed $C_3$, union over
all starts in each family, at cost $O(\sqrt L)$, suffices.
Otherwise choose the deterministic grid of [triple.md](triple.md)
at horizon $h_0$ and spacing parameter
$\rho=\exp(-\nu\sqrt E)$ with $\nu>0$ fixed small enough that
$h_0^{-1/8}\le\rho\le1/16$ for large $L$. Test just
$O(1/\rho)$ representatives, rounding up as in that family
reduction. Outside an additional probability $O(\rho\ln(1/\rho))$
every start coalesces with a representative in its initial ordinary
part, and can then follow it. Saving at every subsequent halving
count differs by at most $k$ from the representative's since the
initial exponent is included in equality at coalescence.
This is $o(\sqrt{he})$ since $e\to\infty$. Thus Property 2 holds
after choosing $\eta$ small enough. Both cases give the claimed
bound after summing the failures over intervals. These are tests
of finite horizons, with no assumption that the original low bits
are still fresh after the selected prefix.

### Terminal comparison

Use remaining budget $E'=E-me\sim(2\delta/3)E$. For fixed $b$,
restrict the preceding start tests to
$$
                  L-3\delta L/4\le r\le L-\delta L/2.
$$
Except on probability $O(\exp(-c_4\sqrt E))$ every tested state
has a path to 1 with at most $E'$ exceptions and length
$$
                   \le c_0(L-r)-(1-\xi)\kappa
                                   \sqrt{(L-r)E'/\beta}.       \tag{6}
$$

Indeed for each exponent $a'$ tested, any specified integer
representative $x'$ at distance at most $D_0+1$ from
$3^{a'}n/2^b$ has atom bound $O(1/Y)$ and lies in
$[Y/2,4Y]$ for $Y=2^{L-r'}$, $r'=b-\alpha a'$.
This follows as in [Section 5 of the ordinary progression proof](ordinary-progressions.md#5-the-final-test)
because $M2^{-r'}=Y/H$ is exponentially small. It still holds
after extending each tested exponent interval to the right by
$O(\sqrt L)$ as needed for a grid.

Apply [Section 2 of the sharp octave upper construction](sharp-upper.md#2-finite-stage-induction)
on a bounded number of octaves covering this range.
With failure probability $O(\exp(-c_5\sqrt E))$, a specified
representative has a path satisfying (6) with $r'$ in place of
$r$ and $\xi/2$ in place of $\xi$, starting with at least
$h_1=\lfloor c_6 L\rfloor$ ordinary shortcuts for some fixed
$c_6>0$ that can be taken as small as desired. Here
$L-r'\asymp_\delta L$, the $O(1)$ changes of logarithm are
absorbed by taking a slightly smaller tolerance in that theorem,
and $E'=o(L-r')$ uniformly.

For $\sqrt E\ge C_3\ln L$ take $C_3$ large enough to union over
all $O(L)$ integer candidates, enumerated by the exponent and
a bounded integer shift after taking the floor. Otherwise take
the grid with horizon $h_1$ for each interval of exponents of
length $\lfloor\sqrt{h_1}\rfloor$, as in the preceding subsection.
Use $c_6\le\chi$ and then $\nu$ sufficiently small compared with
both $1/C_3$ and $c_5$. The grid test for coalescence uses only
this finite horizon and hence the same arithmetic transfer.
The test for success on a representative uses its atom bound.
A union bound covers both types of failures.

Use the successful continuation after coalescence. The change in
up count before merger from the representative's is at most
$\sqrt{h_1}$, and $|r-r'|=O(\sqrt L)$. The resulting changes
in the bound are $o(\sqrt{LE})$, absorbed by the slack $\xi/2$.
Summing over $O_\delta(1+\sqrt E)$ grids proves (6).

### Choosing marks and adding savings

For every successful stage the gain through any of its first $h$
halvings is at most $\beta h+C_2\alpha\sqrt{he}=\beta h+o(h)$.
The final gain is at least $\beta(h+h_0)$. Take first passages to
even integer additional gains in
$$
              [\beta(h+h_0/4),\ \beta(h+3h_0/4)] .
$$
There are at least $\beta\eta h/5$ such marks, all after halving
$h$ and distinct in the halving count. The entering offset
$Z\le D_0$ has contribution below 1 at each mark. New contributions
sum over the marks to at most $4h/3$ by the geometric estimate in
Section 1, since the total up count is at most $2h$.
Choose $D_0$ sufficiently large in terms of $\eta$ so that at
least $\beta\eta h/10$ marks have $Z\le D_0$. This threshold on
$D_0$ is independent of $C_2$.

Use Markov's inequality as in the ordinary progression proof.
Except on probability $O(\exp(-c_7\sqrt E))$, the initial
test passes and fewer than $\beta\eta h/20$ times $b$ fail
either the stage or the terminal comparison tests. Use $m$ stages,
choosing at each one of the available marks with neither test
failing, stopping the stage there. The selected gains satisfy
$$
          i\beta h\le r\le i\beta(h+h_0)+O(i)
$$
after $i$ stages. Thus the last marks lie in the terminal
comparison range if $\eta$ is sufficiently small in terms of
$\delta$. All intermediate marks lie in the stage test range
with $K$ sufficiently large by Properties 1 and 2, and
$b\le m(h+h_0)\le10L$. This confirms legality of the induction.

Combining (6) with (4) for the final selected mark gives total
length at most
$$
      c_0 L-(1-\xi)\kappa
                  \left(m\sqrt{he}+\sqrt{(L-r)E'/\beta}\right).
$$
The parenthesis divided by $\sqrt{LE/\beta}$ is at least
$$
       m\omega+\sqrt{(1-m\omega-O(\eta))(1-m\omega)}+o(1).
$$
Since $m\omega=1-2\delta/3$, this is arbitrarily close to 1 from
below for sufficiently small $\eta$. Thus taking $\xi$ and then
$\eta$ sufficiently small proves the upper bound in (1). All
budget and length estimates concern actual operations on a single
concatenated path. In particular the $m$ budgets plus $E'$ total
at most $E$.

## 3. The prefix condition

For (3) follow the given word through $B$ halvings. Write $a$
and $e_0$ for its up and exception counts. As in
[the ordinary progression proof](ordinary-progressions.md#1-statement),
the actual state has the form
$$
      x=M' y+d',\qquad M'=3^a M/2^B,\qquad 0\le d'<2M'.
$$
The same argument works with exceptions since the additive part
of a word with $a$ ups and $B$ halvings is still at most
$\sum_{i=1}^a3^{a-i}$. The word's exception charges through the
last halving are the same on every lift. The modulus $M'$ is odd,
its part outside $S$ is unchanged, and
$$
  L'=\log_2(M'H)=U+o(T),\qquad H\ge 2^{(\delta/2)L'}
$$
for large $L$ since $A\le B/\alpha+O(1)$.
Apply the upper construction at the new scale with
$E-e_0\sim E$. Adding the prefix cost $B+A+o(T)$ proves (3)
and its stated failure estimate.

