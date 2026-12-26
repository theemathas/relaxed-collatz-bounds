# Ordinary time, invariant labels and Gaussian laws in Lean

Write $T$ for the ordinary map, with one time unit for each operation.
Thus $T(x)=x/2$ on even inputs and $3x+1$ on odd ones. Use

$$
 \lambda=\ln(4/3),\qquad r=3/\lambda,\qquad
 \sigma^2=2(\ln 6)^2/\lambda^3.
$$

Let $\Phi$ be the CDF of the centered Gaussian with variance $\sigma^2$.
In these results $r$ is the ordinary clock constant. The optimal relaxed
clock has a different constant. No estimate here proves uniform
logarithmic time or ordinary convergence.

## Natural densities of first passages

1. [Bounds.Track.first_passage](../../Bounds/LadderTrackGaussian.lean)
   takes any real-valued function $y$ on integers with $y(x)\to\infty$
   and $\ln y(x)=o(\ln x)$. For every real $t$, the set of positive
   integers $x$ whose ordinary orbit first reaches a value at most
   $y(x)$ by time
   $$
     r\ln(x/y(x)) + t\sqrt{\ln(x/y(x))}
   $$
   has natural density $\Phi(t)$. Failure to reach the threshold
   counts as failure of the event. Monotonicity is unnecessary.

2. [Bounds.Track.simultaneous and selectable](../../Bounds/LadderTrackGaussian.lean)
   apply to a band $Y(N,x)$ of real thresholds, possibly chosen using
   the path itself. For each fixed $u\in\mathbb N,\ c>0$, require
   $\varnothing\ne Y(N,x)\subseteq[2^u,N^c]$ outside $o(N)$ points
   of $1\le x\le N$. The proportion satisfying the preceding time
   bound simultaneously for all $y\in Y(N,x)$ tends to $\Phi(t)$.
   The same limit holds for existence of at least one such $y$.

3. [Bounds.Track.independence](../../Bounds/LadderTagPassage.lean)
   gives a uniform factorization. Call $A$ invariant when
   $A(x)\iff A(T(x))$ for all $x$. Its natural density $p_A$ exists
   by [Bounds.Basin.limit](../../Bounds/BasinDensity.lean). For each
   band as above and any test between the simultaneous and existential
   events, the proportion both passing the test and belonging to $A$
   is $p_A\Phi(t)+o(1)$. The error is uniform in $A$. In particular,
   the invariant set can change with $N$.

4. [Bounds.Track.ordinary](../../Bounds/LadderTagStop.lean) treats
   actual visits to 1. Let $p$ be the natural density of inputs that
   ever reach 1 under ordinary iteration. Then
   $$
   \lim_{N\to\infty}\frac1N\#\{1\le x\le N:
     \exists j\le r\ln x+t\sqrt{\ln x},\ T^j(x)=1\}=p\Phi(t).
   $$
   The proof leaves $p$ unidentified, including whether $p>0$.
   Thus this is a subdistribution formula. More generally
   **Bounds.Track.stop** works for any bounded target set whose basin
   of eventual hits is invariant. One example is a point on any cycle.

These are statements about single operations. The limiting variance
would change if an odd up and the following halving were combined.
All four statements use only the three standard Lean axioms.

## The ordinary score and a relaxed policy

The [score](../../Bounds/LadderPolicy.lean) is
$$
 S_R(x)=\min_{j\ge0}\big(j+R\lfloor\log_2 T^j(x)\rfloor^2\big).
$$
Take the first minimizing time $h_R(x)$. Checking up to the initial
penalty suffices, because the first term of the objective is $j$.
This rule uses lookahead. Time measures the number of path operations,
without charging for finding the path. The Lean convention at $x=0$
has zero score.

For every fixed positive integer $R$,
[Bounds.Plan.all](../../Bounds/LadderPolicyAll.lean) gives
$\mathbb E S_R=r\ln N+O_R(1)$ on $[0,N)$. The normalized scores
$(S_R-r\ln N)/\sqrt{\ln N}$ satisfy the Gaussian characteristic-function
limit [Bounds.Normal.score_clt](../../Bounds/LadderNormalGaussian.lean).
[Bounds.Normal.CLT.cdf and ArrayCLT.weak](../../Bounds/EntropyCDF.lean)
supply the probabilistic interpretation.

Choose a positive integer $R$ large enough that the uniform quadratic
bound on $\tau$ holds with coefficient $R$. Use $h_{2R}$ ordinary
operations and take a shortest relaxed path thereafter. Put $L$ for
this suffix length and $D=h_{2R}+L$ for the total duration. At the
terminal state $y=T^{h_{2R}}(x)$, simple comparisons of the two
penalties give
$$
 2 S_R-S_{2R}\le h_{2R}\le D\le S_{2R},
 \qquad L\le S_{2R}-S_R .
$$
[Bounds.Plan.mean](../../Bounds/LadderPolicyPath.lean) and
[Bounds.Normal.gaussian](../../Bounds/LadderNormalGaussian.lean)
give a fixed policy satisfying
$\mathbb E h_{2R}=r\ln N+O(1)$,
$\mathbb E D=r\ln N+O(1)$ and $\mathbb E L=O(1)$,
and the same Gaussian limit for $h_{2R}$ and $D$.
[Bounds.Normal.policy_cdf](../../Bounds/EntropyIndividual.lean)
uses individual center $r\ln x$ and scale $\sqrt{\ln x}$ on
$1\le x\le N$. Every exception occurs in the suffix.
These policy results include trust in upstream native verification
through quadratic descent. The ordinary score estimates and
first-passage laws are independent of this.

## Proof outline

### Controlling the ordinary trajectory

[Bounds.Clock.uniform](../../Bounds/LadderClock.lean) gives absolute
$C,c,K>0$ such that for every integer $z\ge1$, except for at most
$NK e^{-cz}$ starts below $N$, some $j$ has $T^j(x)\le 2^z$ and
$$
 \big|k+r\ln T^k(x)-r\ln x\big|\le C\sqrt{z\ln x}
 \qquad(0\le k\le j).
$$
The direction excluding overfast prefixes comes from
[Bounds.Clock.prefixes](../../Bounds/LadderClockPrefix.lean),
which also controls paths with exceptions. For the other direction
use the [joint Fourier estimate](tao-lean.md) to transport the
running upper bound. The
[resampling step](../../Bounds/LadderClockUniform.lean)
replaces a range of size $N$ and deviation parameter $u$ by a
smaller range of size $M$ with $v^2\ln M=u^2\ln N$.
The resulting estimate has an inverse-logarithm loss. It suffices
for smaller $z$. For larger $z$, short ordinary blocks and tests
at all eligible intermediate states absorb the number of tests
into the exponential tail. See the [combination](../../Bounds/LadderClockAll.lean).
The corresponding simultaneous first-visit statement for all
targets from $2^z$ up to $x$ is [Bounds.Limits.passage](../../Bounds/EntropyPassage.lean).

### Why the mean correction is bounded

First work on the odd inputs $2x+1$ with $0\le x<N$.
Let $d=\lfloor\log_2 N/1000\rfloor$. The comparison uses an
observation block before the score minimizer. For large $d$ the
[early minimizer estimate](../../Bounds/LadderPolicyDelay.lean)
shows that the proportion minimizing before time $40d$ is at most
$2/d^8$. Here one uses the ordinary visit estimate with a slightly
larger time constant. Up to a minimizing time, the identity
$S_R(x)=j+S_R(T^j(x))$ is exact by optimality.

The [one-step law](../../Bounds/LadderPolicyLaw.lean) says that the
probability of **any** score event changes by at most $d^{-7}$ if
we replace the score by
$$
 s+d+ S_R(2x'+1),\qquad
 0\le x'<M_s=\lfloor 3^d N/2^s\rfloor.
$$
Use uniform $x'$ conditional on $s$. The weight of $s$ is the
probability of a sum of $d$ independent geometric waiting times
for heads with a fair coin, retaining $|s-2d|\le d/1000$.
Discarded mass is already included in the bound. This transition is
obtained by comparing the original walk and the proposed replacement
after extra blocks, using the joint Fourier estimate. It requires no
conditional uniformity claim about the original orbit.

The tested cost has size $O_R(d^2)$. The resulting expectation
comparison is accurate enough to replace $\ln M_s$ by
$\ln N-\lambda d-(s-2d)\ln 2$ with summable error. The deterministic
term $3d$ cancels $r\lambda d$. The fluctuation
$(1-r\ln 2)(s-2d)$ has negligible truncated mean by
[geometric bias control](../../Bounds/EntropyBias.lean). Thus the
mean correction propagates with a loss at most $10^6/d^3$
for all sufficiently large $d$. The
[induction](../../Bounds/LadderPolicyBound.lean) reserves
$1/(1+\ln N)$ in the desired bound. The increase of that reciprocal
under one step pays for this loss. At even inputs
$S_R(x)\le S_R(2x)\le S_R(x)+1$, sufficient for the
[extension](../../Bounds/LadderPolicyAll.lean) to all inputs.

### The characteristic-function limit

At frequency $v$ use the model
$$
 \exp(i v r\ln N - Vv^2\ln N),\qquad
 V=(1-r\ln2)^2/\lambda=(\ln6)^2/\lambda^3.
$$
The replacement law contributes a centered geometric phase at frequency
$(1-r\ln2)v$. Its
[finite Fourier bound](../../Bounds/EntropyGeometric.lean)
supplies precisely the model's missing factor
$\exp(-(1-r\ln2)^2v^2 d)$ with error
$O(d|v|^3+d^{-5})$. The damping term can first be evaluated at
$\ln N-\lambda d$ because the
[mean absolute displacement](../../Bounds/LadderNormalDrift.lean)
of $\ln M_s$ from this value is $o(d)$.

For every $\eta>0$, all sufficiently small $|v|$ give a
[uniform approximation](../../Bounds/LadderNormalAll.lean)
with error at most $\eta(1+v^2\ln N)$, simultaneously for every
positive $N$. The
[single-step bound](../../Bounds/LadderNormalJump.lean)
spends at most $\eta d v^2/200+10^6/d^3$. The first term is paid
by the logarithmic change of scale. The
[odd-input induction](../../Bounds/LadderNormalBound.lean)
reserves $\min(\eta/2,1/(1+\ln N))$ to pay the second term.
Continuity at frequency zero handles the finitely many small scales.
Set $v=\theta/\sqrt{\ln N}$ and remove the centering phase.
The [empirical Lévy argument](../../Bounds/EntropyLevy.lean)
and [Gaussian interpretation](../../Bounds/EntropyCDF.lean)
give weak convergence and CDF convergence.

### Comparing the score to actual first-passage times

The key strengthening over a concentration estimate is
[Bounds.Track.scale](../../Bounds/LadderTrackScale.lean).
Given any $\delta>0$, there are $u\in\mathbb N$ and $c>0$ such that,
for every sufficiently large $N$, outside $\delta N$ points of
$[0,N)$, the first passage $H_y$ to a value at most $y$ exists
simultaneously for all real $2^u\le y\le N^c$ and satisfies
$$
 |S_1(x)-H_y(x)-r\ln y|\le \delta\sqrt{\ln N}.
$$
The centered residual is small even though $r\ln y$ can be much larger
than the fluctuation scale.

First use upper threshold $2^z$. The event that the error is at most
$A\sqrt z$ at every threshold in $[2^u,2^z]$ is unchanged by deleting
a prefix before both the optimizer and the first visit to $2^z$.
This [stability](../../Bounds/LadderTrack.lean) permits
[resampling](../../Bounds/LadderGateLaw.lean) down to
$10z\le\ln N\le 2000z$ with total extra probability cost at most $1/z$
on odd inputs. On that band the ordinary running bound gives both
$S_1(x)=r\ln x+O_u(\sqrt z)$ and
$H_y(x)=r\ln(x/y)+O_u(\sqrt z)$, except for proportion
$O(\exp(-a u)+1/z)$ for some $a>0$. The exceptional count includes
starts below the upper threshold. For the score comparison, the quadratic penalty
at any state dominates $r$ times its log up to an absolute constant.
A visit to $2^u$ gives an upper bound. If the minimizer lies beyond
the visit, even the elapsed time of that visit gives the necessary
lower bound. See [the local estimates](../../Bounds/LadderTrackLocal.lean).
[Bounds.Track.terminal](../../Bounds/LadderTrackLaw.lean)
extends the result to all inputs. Taking $z$ a small fixed multiple of
$\ln N$ yields the simultaneous comparison.

On $1\le x\le N$ outside another small exceptional set,
$\ln(N/x)$ is bounded by a constant depending on the desired accuracy.
The [scale comparison](../../Bounds/LadderTrackCompare.lean)
converts the score comparison into agreement of each first-passage
test with the score test outside a strip of arbitrarily small
width on the normalized scale. The
[clipping argument](../../Bounds/LadderTrackClip.lean)
changes the empirical statistic by a quantity vanishing in probability
to make the threshold test exact. This gives the claimed CDF limits,
including both adaptive tests.

### Invariant predicates and bounded terminal targets

For an invariant predicate $A$, the
[tagged one-step law](../../Bounds/LadderTagLaw.lean)
retains the indicator of $A$ along with the score. This works because
the indicator is unchanged through the observation block.
The recursive consequence
[Bounds.Tag.widen](../../Bounds/LadderTagAll.lean) has no
smoothness requirement on a set $H$ of natural-number scores.
For each $\eta>0$ some integer $W$ works for all sufficiently large
$N$, every invariant $A$ and every $H$. For $x$ uniform on $[1,N]$ it gives
$$
 \Pr(A(x), S_1(x)\in H)
 \le p_A\Pr(\operatorname{dist}(S_1(x),H)\le W)+\eta.
$$
Here the enlarged set contains precisely the integers within $W$ of
at least one integer in $H$. At the bottom of the induction use
[uniform convergence of the odd frequencies](../../Bounds/BasinStop.lean)
and let $W$ cover the entire score range on that finite band.
Adding the same elapsed time to two scores preserves their distance.
The induction remains uniform in $H$, including when the set changes
after the elapsed time is taken into account.

A constant shift in the score threshold vanishes on Gaussian scale.
Applying the bound also to the complementary invariant event gives
[uniform factorization for scores](../../Bounds/LadderTagGaussian.lean).
The earlier comparison for first passages has an exceptional set of
vanishing proportion, so the same conclusion holds there.

Finally, let $Q$ be bounded and its basin $A$ invariant.
At the first visit to $[1,2^u]$ the finitely many possible states
in $A$ have a finite common bound on their remaining ordinary time to
$Q$. This bound may be ineffective and need not be known numerically.
Conversely, an ordinary visit to $Q$ by time $j$ implies
$S_1(x)\le j+O_Q(1)$. Together these comparisons give
[Bounds.Track.stop](../../Bounds/LadderTagStop.lean) by applying
the factorization within $A$. The basin of 1 is invariant because
1 lies on the cycle $1,4,2$.

## Joint fluctuations of the operation counts

[Bounds.Tally.joint](../../Bounds/LadderTallyGaussian.lean)
uses a fixed score policy as above. On $[0,N)$ denote by $U,D$
the counts of ups and halvings for its **whole path**, setting both
to zero at 0. The theorem works for every choice among shortest
relaxed suffixes. For any real $u,v$, set
$$
 X=uU+vD,\qquad m=(u+2v)/\lambda,\qquad
 q=(u\ln2+v\ln3)/\ln6.
$$
Then $\mathbb E X=m\ln N+O_{u,v}(1)$.
For $q\ne0$, $(X-m\ln N)/(q\sqrt{\ln N})$ has limit CDF $\Phi$.
At $q=0$ the stronger bound
$\mathbb E|X-m\ln N|=O_{u,v}(1)$ holds.
Thus the two counts fluctuate in just one direction on Gaussian scale.
The formal statement uses all linear projections. It makes no
moment-convergence assertion about the normalized counts.

To see why, at a state $w$ with $s$ steps remaining in the ordinary
prefix, optimality gives $s\le R'\lfloor\log_2 w\rfloor^2$ where
$R'$ is the actual policy coefficient. Thus $s^2=O_{R'}(w)$.
The logarithmic error in modeling an up by multiplication by three
is at most $1/w$. Summing along the path costs only $O_{R'}(1)$
by an [inverse-square estimate](../../Bounds/LadderTally.lean).
The mean log of the stopping state is bounded by the mean penalty
plus a constant, and the remaining relaxed steps have bounded mean.
Hence
$$
 \mathbb E |U\ln3-D\ln2+\ln N|=O(1).
$$
The [mean corrections](../../Bounds/LadderTallyBound.lean)
and all linear projections follow from combining this with the total
time estimates. This argument includes the upstream native trust cost.

## Replay

From the project root use Lean 4.28.0 and the configured external
dependency. The two entry points below import the proof layers for
first passage and joint operation counts respectively.

```sh
lake --no-cache build Bounds.LadderTagStop Bounds.LadderTallyGaussian
```

The files print selected axiom lists. The standard three are
`propext`, `Classical.choice` and `Quot.sound`. Results using the
uniform relaxed bound can additionally report `Lean.ofReduceBool`
and `Lean.trustCompiler`. No new axioms, admissions or native
checks are used in these modules. For the related
bounds with exception caps, see [the cap guide](variable-lean.md).
