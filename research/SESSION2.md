# Second research session · Lean results and open questions

26 December 2026. This supersedes the status in the [first handoff](HANDOFF.md).
No unconditional uniform $O(\ln x)$ or $O((\ln x)^{2-\delta})$ bound
for any fixed $\delta>0$ was obtained. There is no counterexample here.
The strongest worst-case upper bound proved is
$O((\ln x)^2/\ln\ln x)$. The estimates with power savings in Section 2
are *distributional*.

Unless explicitly labeled otherwise the results below have Lean 4.28.0
proofs. Names beginning with a capitalized namespace below are relative
to `Bounds`. See [LEAN.md](../LEAN.md) for build, audit and trust.
Read the linked statements and definitions together. The guides explain
the mathematics. The checked declarations take precedence over the guides.

Both moves cost one. A witness with $a$ ups and $b$ halvings has
length $a+b$. Only ups at even inputs count towards its exception
count $e$. We write $\tau(x)$ for minimum length to 1 and $\tau_F(x)$
for the minimum subject to $e\le F$ (infinity if infeasible). All
logarithms of real variables are natural unless a base is shown.

## 1. Worst-case length, all pairs and the arithmetic obstacle

**Total length.** [steps_log_saving](../Bounds/LogBound.lean) proves
that for one absolute $C$ and **all** $L\ge2$, $0<x,y<2^{L+1}$,
$3\nmid y$, there is a path of $t$ single operations from $x$ to $y$
with
$$
             (1+\lfloor\log_2 L\rfloor)t\le C L^2 .
$$
In particular $y=1$ gives the advertised bound. Neither the forward
nor the reverse cost is being omitted.

**Proof route.** The [finite rules](../LEAN.md) and their inverse
counterparts give descent and an exact representation for a group
of descents. [The sparse arithmetic proof](recurrence/lean-ladder.md)
uses the equation
$$
 Dx+\sum_{u<J} c_u\,2^{j_u}/3^{i_u}=D\,2^b y/3^a.
$$
For $2^L\le x\le 2^{L+1}$, under the coefficient, exponent and ratio
bounds in [Block](../Bounds/Block.lean), with $s\ge10^6$,
$2^{4s}\le m\le L$ and $J,K\le2^{\lfloor L/s\rfloor}$, the bound is
$sb\le100000(m+J+1)L$. The parameters $J,K$ measure the number
of terms and their allowed sizes. A violation would produce many
nearly divisible samples along a geometric progression very close
to 1. Pigeonhole integer weights cancelling initial binomial moments.
At the first nonzero moment, move through the binomial transform
until its scale is large compared with the errors and small compared
with the modulus. Neighboring moments then force that nonzero
integer to have size strictly below 1. Sign changes of the truncated
tail are handled by cuts at half integers. Take $m=2^{4s}$ and
$s=\lfloor\log_2 L/8\rfloor$ for large $L$ in
[the transfer](../Bounds/LogTransfer.lean).
The arithmetic estimate [ladderLog](../Bounds/LadderLog.lean) uses
only the three standard axioms. The full path theorem also depends
on finite certificates checked by native evaluation.

**Variant.** [Signed.log_saving](../Bounds/LogBound.lean) gives the
same asymptotic order with a constant depending on any fixed
$c\in\mathbb Z$ for all *reachable* pairs, with $U(x)=3x+c$ and all
states positive.
 For $c=5^{2k+2}$, [Signed.joint_lower](../Bounds/SparseSignedLower.lean)
gives $0<x<c$ reaching 1 only at cost at least $(2/5)\sqrt c$.
Thus a bound polynomial in the combined bit lengths with a universal
constant fails for this family.

**Slow inputs for the original dynamics.**
[Progression.tau_worst_explicit](../Bounds/ProgressionLimit.lean)
gives $\tau(x)>6.7779\ln x$ infinitely often. More generally, put
$\Delta=1/\ln2+1/\ln3$ and let $F$ be the cap curve in Section 3.
For $0<\delta<1$ and $\delta\Delta<\epsilon$, some $\sigma>0$ works
for all sufficiently large $N$ and every $N^{1-\sigma}\le H\le N$.
At least $N^\delta$ inputs $x\in[N,N+H)$ have **every** path to 1
satisfying
$$
    (a+b)/\ln x\ge F(e/\ln x)+\Delta-\epsilon .
$$
See [Progression.intervals](../Bounds/Intervals.lean). Force low
bits all equal to 1, then count possible rare fast continuations
at record positions. See [the progression argument](speed/progression-lean.md).
The required [two-base separation lemma](bounds/roth.md) is proved
from scratch via a polynomial index argument. Its large-scale
threshold is ineffective. The [elementary logarithm bound](bounds/logarithms.md)
is a different, effective result for differences of pure powers.

## 2. Optimum time and conditioned minimum up counts

Let $A_b(x)$ be the minimum number of ups to perform $b$ halvings
with arbitrary endpoint. The optimizer may reconsider all earlier
choices. The input is determined modulo $2^b$ for this optimization.
Set
$$
 \mu=\inf_{b\ge1}\frac{\mathbb E A_b}{b},
 \qquad s=\frac{1+\mu}{\ln2-\mu\ln3},
$$
using a uniform input in $[0,2^b)$ in each expectation.

* [Density.speed_tails](../Bounds/SpeedLimit.lean) gives convergence
  of $\tau(x)/\ln x$ to $s$ in natural density. At each fixed positive
  tolerance the lower and upper tails have sizes at most $N^{1-c}$
  and $N e^{-c'\sqrt{\ln N}}$ respectively for all large $N$.
  [Canonical rewriting](speed/canonical-lean.md) and a [finite drift
  test](../Bounds/DensityNumerical.lean) give $4.425<s<5.488$.
  These two numerical inequalities are formally checked. See
  [the speed proof](speed/lean.md) and [finite rational enclosures](speed/certificates.md).
* [BasinMean.tau_rate](../Bounds/BasinBiasTime.lean) gives constants
  $A,c>0$ and an integer $k\ge1$ such that for large $N$
  $$
    \#\{1\le x<N:|\tau(x)-s\ln x|\ge A(\ln x)^{1-1/k}\}
        \le N\exp(-c(\ln N)^{1/k}).
  $$
  Moreover, [tau_expectation and tau_moments](../Bounds/BasinBiasMoments.lean)
  control the mean and all fixed positive integer moments of the
  error around $s\ln N$. The proof uses a large $k$. The result
  gives no square-root bound on optimal fluctuations. See
  [the shrinking window argument](speed/tau-rate.md).

**Uniformity in the starting word.** For every $i\ge0$, $0\le d<2^i$
and $n\ge1$, let $X$ be uniform in $[0,2^n)$ and write
$Z=A_{i+n}(d+2^i X)-A_i(d)$. There are absolute constants $K,\eta>0$
such that
$$
 |\mathbb E Z-\mu n|\le K n^{1-\eta}.
$$
See [Rejoin.bias](../Bounds/RejoinRate.lean) and the
[concentration version](speed/tau-rate.md). This includes the case
$i=0$. The key is a [comparison](speed/return.md) of the cost
of a full optimum with the cost measured from an optimal cut.
That comparison has a displacement cost at a prescribed cut.
At geometrically separated first crossings the sum of the errors
is only linear. Many cut positions work with constant cost, so the
proof can average over them. Applying the resulting inequality at
[two fixed fractions](speed/prefix-mean.md) contracts the simultaneous
error bound over scales.

**Lower-tail exponent, uniform to the edge.** Define
$$
 P(\theta)=\sup_{b\ge1} b^{-1}\ln\mathbb E\exp(-\theta A_b),
 \qquad R(p)=\inf_{\theta\ge0}\{P(\theta)+p\theta\}.
$$
For some absolute $C$ and every $p\ge0$, simultaneously for all
the above choices of $i,d,n$,
$$
  \big|\ln\Pr(Z\le pn)-nR(p)\big|\le C+13\ln(n+1).
$$
See [BasinMean.conditional_cdf](../Bounds/BasinPressureConditional.lean)
and [sharp_cdf](../Bounds/BasinPressureSharp.lean). Here the
probability is strictly positive by extending an optimum with
halvings. $R(p)<0$ exactly for $p<\mu$ in this range.
For each fixed $\theta>0$ the corresponding [log Laplace error](../Bounds/BasinPressureUniform.lean)
is bounded by a constant depending only on $\theta$. A polynomial
comparison of distribution functions, a finite tilt chosen to
balance the two sides of a threshold, and concatenation of prefixes
at complementary lengths give the sharp logarithmic error. See the
[pressure guide](speed/prefix-mean.md). An absolute constant in the
probability ratio for *all* thresholds remains open here.

**Full profiles.** [Steer.infinite and Steer.envelope](speed/profiles.md)
classify which functions of the extra horizon can occur as
$(A_{i+j}-A_i)\ln3$ on coherent binary continuations of any given
word, up to absolute bounded error. They are exactly the profiles
starting at zero with successive increments in $[0,\ln2]$, up to that
error. Choose an extension to hold the cost constant, or align the
next high bits with an integer reference just beyond the largest
possible normalized output to force maximal growth. Switch at first
crossing of the profile. The converse follows from the uniform
[slope control](speed/horizon.md).

For $B+G\le KM$, $0\le d\le 2^B3^G$ put $a=A_B(d)$.
[Horizon.law](../Bounds/HorizonLaw.lean) gives the center
$$
       B+a+s(M\ln 2+(G+a)\ln 3)
$$
for $\tau(d+2^B3^G y)$ on $2^{M-1}\le y<2^M$. For fixed $K$ and
$\epsilon>0$ at most $2^M e^{-c\sqrt M}$ inputs per progression miss
by more than $\epsilon M$ for large $M$.
[Steer.spectrum](../Bounds/HorizonSpectrum.lean) therefore lets one
prescribe the centers along an entire nested family of residues.

**Probability of tracking an entire profile.** Fix $\epsilon>0$.
There exists $W>0$ such that for all sequences of slopes
$0\le p_j\le\mu$, every low word and every $n$, putting
$Z_k=A_{i+k}(d+2^i X)-A_i(d)$ as above,
$
 \Pr(\forall k\le n,\ |Z_k-\sum_{j<k}p_j|\le W)
    \ge \exp\big(\sum_{j<n}R(p_j)-n\epsilon\big).
$
For each constant slope $p$ in this range and each fixed width, the
upper bound $\exp(n(R(p)+\epsilon))$ holds eventually, uniformly in
the prefix. These [two theorems](../Bounds/TubeLaw.lean) count binary
inputs, not realizations by a common optimal word. The [proof](speed/tubes.md)
uses the interval counts on long blocks followed by a short correction
to reset discrepancy into $[-1,0]$. Concavity handles varying slopes.
This is a lower bound only for the varying profile. Even at constant
slope, the rate need not be attained at any one width exactly.

## 3. Exceptions and the tradeoff curve

Put $B_0=3/\ln(4/3)$. For $r\ge0$ let $s(r)$ be the limiting cost
per $\ln x$ of minimizing total time plus $r$ per exception, so
$s(0)=s$. For the precise equation using minimum $a+t e$ at fixed
halving count, see [the price proof](speed/price-lean.md).
Define $F(\rho)=\sup_{r\ge0}\{s(r)-r\rho\}$. The following are
distinct results.

1. [Budget.typical](../Bounds/BudgetLimit.lean). For **each fixed**
   $\rho>0$, $\tau_{\rho\ln x}(x)/\ln x$ tends in natural density to
   $F(\rho)$. The upper estimate includes feasibility. The two
   fixed-tolerance tails have the same orders as in Section 2.
   Finite [weighted interval certificates](speed/weighted-certificates.md)
   have proved soundness and completeness at rational arguments.
2. [Budget.orders](../Bounds/BudgetOrders.lean) gives
   $B_0-s(r)\asymp1/(1+r)$ and
   $B_0-F(\rho)\asymp\sqrt{\rho}$ near zero. In particular the
   limiting value $F(0)=B_0$ does not assert feasibility with **zero**
   exceptions.
3. [Cap.bounds](../Bounds/LadderCap.lean) gives absolute $c,C,K>0$.
   For each $N$ and real $E\ge1$, except for at most
   $KN e^{-c\sqrt E}$ inputs $1\le x<N$, **all** $E\le F'\le\ln N$
   satisfy
   $$
     c\sqrt{F'\ln x}\le B_0\ln x-\tau_{F'}(x)\le C\sqrt{F'\ln x}.
   $$
   Thus the square-root order persists even with arbitrarily slowly
   diverging caps. This required a separate [variable cap proof](recurrence/variable-lean.md).
   Combining a [one-exception block](speed/single.md) with
   [aggregation](speed/aggregate.md) constructs the savings.
   A [coupling](speed/coupling.md) and a [simultaneous path bound](speed/variable-lower.md)
   limit how much any competitor can gain.

For any feasible cap, even one depending on a pair of endpoints,
the [charge formula](recurrence/pareto.md) relates minimum total
length and minimum $2a-b$ up to a bounded additive error after
rescaling. This is an all-input result.

[Prefix.recover and Prefix.collatz_iff](recurrence/prefix-lean.md)
use a finite majority comparison on the lifts $d+2^M y$ to recover
the minimum exception threshold of a fixed positive $d$ eventually.
The cap counts ups at even inputs through the $M$th halving of
that lift. Later operations are unrestricted.
Ordinary Collatz is equivalent to infinitely many passing zero-cap
ballots for each $d$. There is no effective stabilization bound here.

## 4. Ordinary motion and the final relaxed suffix

Let $T$ be the ordinary map counting one operation per iteration.
All densities here are natural. The convergence density of ordinary
Collatz is **unknown**.

* [Ordinary.visit_power](../Bounds/OrdinaryPower.lean). For each
  $C>B_0$, some $a,K>0$ work for all integers $N,z\ge0$. Among $1\le x\le N$
  at most $KN e^{-az}$ lack a visit to $[1,2^z]$ at an integer
  time in $[\ln x/20,C\ln x]$. This is a visit, possibly a return.
  For either $R(x)$ the minimum relaxed suffix length after such
  an ordinary prefix (without a target restriction), or $R(x)$ the
  minimum total exceptions on any path to 1,
  $$
     \sum_{1\le x\le N} \exp\!\left(c\sqrt{R(x)\ln(2+R(x))}\right)\le K'N
  $$
  for some $c,K'>0$ (ending_exp and exception_exp). This strengthens the
  proposed one-bit corollary. For each $\epsilon>0$, on a set of
  natural density one there is a path of at most $(B_0+\epsilon)\ln x$
  steps with all exceptions in a final $o(\ln x)$ segment. See [Limits.route](../Bounds/EntropyRoute.lean).
* [Limits.passage](../Bounds/EntropyPassage.lean). Outside at most
  $KN e^{-az}$ inputs below $N$, every real $2^z\le y\le x$
  simultaneously has an ordinary first passage with
  $|t_y-B_0\ln(x/y)|\le D\sqrt{z\ln x}$, for integer $z\ge1$.
* [Basin.uniform](../Bounds/BasinDensity.lean) gives existence of
  natural density simultaneously for all invariant sets, meaning
  predicates with $P(Tx)\leftrightarrow P(x)$. The [quantitative
  version](speed/basin-lean.md) gives absolute error at most
  $3(1999/2000)^k$ as soon as $N\ge 2^{2^{B+12k}}$ for an absolute $B$.
  There are uniform versions in thin residue classes.
* [Track.first_passage](../Bounds/LadderTrackGaussian.lean). For any
  $y(x)\to\infty$ with $\ln y=o(\ln x)$ and each real $t$, the inputs
  reaching $[1,y(x)]$ by ordinary time
  $B_0\ln(x/y(x))+t\sqrt{\ln(x/y(x))}$ have density $\Phi(t)$,
  where $\Phi$ is the centered normal CDF with variance
  $2(\ln6)^2/\ln^3(4/3)$. In particular the count includes failures
  in its denominator. [Track.ordinary](../Bounds/LadderTagStop.lean)
  gives density **$p\Phi(t)$** for reaching 1 by ordinary time
  $B_0\ln x+t\sqrt{\ln x}$, where $p$ is the density of ever reaching 1.
  This does not show $p>0$.
* A **particular relaxed policy**, distinct from the unrestricted
  optimum, has bounded mean correction and Gaussian fluctuations
  on the ordinary scale. [Tally.joint](../Bounds/LadderTallyGaussian.lean)
  treats linear combinations of up and down counts. See
  [the clock guide](recurrence/clock-lean.md) for the policy, centering,
  tie choices and the stronger band and independence statements.

The proof uses [joint Fourier smoothing](recurrence/tao-lean.md),
[resampling the clock with extra ternary digits](recurrence/extra.md)
and [integer first-passage bounds](audit/ordinary-lean.md).
It does not posit that bits stay independent beyond the available
precision. The purely ordinary assertions above use only
propext, Classical.choice and Quot.sound. Finishing by relaxed paths
also uses native certificates.

## 5. Historical claims and status of the evidence

The earlier [audit](audit/README.md) found no fatal defect in the
five historical conclusions under their stated dependencies. The
density-one one-bit variant also survives. Among details that matter
are uniformity in the block size for the growing-dimensional
determinants, the order of limits in the Subspace Theorem proof,
and the full phase intervals and positive lifts in the finite
replacement rules. The 27-bit computation was independently
reproduced. The formal project checks a different, smaller drift
test and strengthens the resulting density estimate.

The stronger all-input theorem is independent of the draft's
Subspace Theorem application and determinant reduction. Those two
specific arguments are still mathematical reviews, not formalizations.
The original Section 8 lower bound was formalized in the first session.
The initial lift check only needs the shadow witnesses emitted by
the same covering tree. It is not a test of every possible pair
satisfying the displacement inequality.
A uniform logarithmic upper bound on that valuation sum is still
unproved here. Its necessity alone does not give a path.

The four generated inputs are reproducible with [lean-certificates.sh](../lean-certificates.sh).
In the fresh run the generators reported 483,091 local words,
3,259 shadows, 148 residue leaves, 97,166 replacement witnesses
with 1,579,680 uses, and a 686,669-state canonical table. The searches
are witness generators. Their success does not establish the theorems
without the checkers and their soundness proofs. No benchmark, search
failure or observed extremal ratio is used as a substitute for a proof.

**Context and priority.** Start with the [pinned upstream paper](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex),
[related work](literature.md) and [comparison of the ordinary limits](audit/limits.md).
[Tao](https://arxiv.org/abs/1909.03562v7) gives the logarithmic-density
background. Natural-density and first-passage results have independent
precursors including [Mazur](https://www.proofatlas.ai/papers/natural-density-log-time-collatz/Mazur_Natural_Density_Collatz_Orbits_in_Logarithmic_Time_v2.pdf)
and [translated-interval work](https://rstation.ai/problems/collatz/papers/191).
[Petojević and Tamura, p. 4](https://arxiv.org/pdf/2611.39424#page=4)
attribute existence of invariant-set densities to Leen even with
invariance required only above a fixed threshold.
The distinctive questions here concern optimization over **all** relaxed
words, exceptional moves as a scarce resource, and arbitrary prescribed
initial words. I found no earlier source for the full set of these
quantitative conclusions. This is an assessment of the search, with
no priority claim for any result. Some arguments were already proposed
in the first session's manuscripts.

## 6. Recommended next work

These are research proposals. They are not additional conclusions of
the Lean proofs.

1. **Worst case.** The current interpolation step needs $m\ge2^{4s}$
   for a saving factor $s$. A polynomial dependence would change
   the exponent after redoing the transfer. The natural next target
   is the missing-sample problem in [stride](recurrence/stride.md),
   [entropy](bounds/entropy.md) and [the grid obstruction](bounds/grid-lean.md).
   An estimate for consecutive samples does not supply one on a
   dense subset. Local clusters, derivative interpolation and tensor
   pruning give obstructions but have not removed the holes. The
   [jet](bounds/jet-interpolation.md) and [real](bounds/arch.md)
   estimates retain losses. Exploit the order of the actual path
   terms or the terminal zero digits of positive integers. The
   profile theorem explains why long fixed binary words by themselves
   are too flexible.
2. **Quantitative optimization.** Try to remove the polynomial
   comparison loss for lower-tail probabilities, or improve the mean
   error towards a square-root scale. The fixed-tilt argument loses
   uniformity at tilt zero. The new count in a fixed width could
   support an information-theoretic formulation. The fast side has
   a rate function. A similarly sharp slow-side law is open here.
   Another target is the leading coefficient of the square-root
   improvement from very sparse exceptions.
3. **Reliability.** Read the actual quantified statements in
   [Audit.lean](../Audit.lean), and compare the proofs and prior
   work on ordinary limits before making any claim to novelty.
   Replaying the finite Boolean checks independently of the native
   compiler would reduce the trust base. Much remains unformalized
   in the first session's reverse-time manuscripts.

A further research session is worthwhile for these narrower objectives.
I would start with a new obstruction using finite bit length. I would
not predict a resolution of the logarithmic conjecture by extending
the present argument mechanically.
