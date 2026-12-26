# Density statements, first passage and comparison with earlier work

This review concerns the statements actually made in Lean. All logarithms
below are natural except in explicit base-two expressions. Write
$B=3/\log(4/3)$. The ordinary map $T$ uses one time unit per $3x+1$
at odd $x$ and one time unit per halving at even $x$.

## What the counts measure

- [Ordinary.visit_power](../../Bounds/OrdinaryPower.lean) uses
  [Meets](../../Bounds/Orbit.lean) with the **individual** clock
  $[\log x/20,C\log x]$, $C>B$. The source interval of
  $\mathrm{mass}(N+1)$ includes 0. Zero succeeds at time 0, and
  positive inputs stay positive, so failure counts exactly the
  misses on $[1,N]$. Uniformity in $N,z$ gives an error fraction
  $K\exp(-az)$ for the target $2^z$. At a fixed small $z$ the estimate
  could be vacuous. There is no assertion here that most orbits reach 1.
- [suffix_spec](../../Bounds/OrbitFinish.lean) supplies both pieces of
  a witness, even though the definition of the minimum has a fallback.
  Zero exceptions force ordinary iteration by
  [Prefix.iterate](../../Bounds/OrdinaryTest.lean).
  The shortest suffix and the fewest exceptions over all trajectories
  are different optimizations. Their stretched exponential moments
  need no assertion that one witness realizes both minima.
- [Cap.bounds](../../Bounds/LadderCap.lean) improves the earlier
  [variable upper bound](../recurrence/variable-lean.md).
  For every $E\ge1$ outside at most $NK\exp(-c\sqrt E)$ inputs
  $0\le x<N$, all real $E\le F\le\log N$ give
  $c\sqrt{F\log x}\le B\log x-\tau_F(x)\le C\sqrt{F\log x}$
  on positive inputs. Here $\tau_F$ minimizes cost subject to at most
  $F$ exceptions. The upper cost bound supplies a feasible path, and
  the lower cost bound tests **every** feasible path. A path can depend
  on $F$. If $E>\log N$ the quantified interval is empty. In particular
  this comparison cannot be used at $F=0$.
- [Limits.ordinary and Limits.caps](../../Bounds/EntropyLimits.lean)
  give the natural-density-one consequences for any divergent real
  target $f(x)$ or cap floor $E(x)$ respectively. Fix a cutoff to make
  the uniform tail small, discard a finite initial interval where the
  divergent function might be smaller, then let the error go to zero.
  No monotonicity or independence is used. The good set can depend on
  the functions. In the cap statement one simultaneously gets every
  $F\in[E(x),\log x]$. The lemma `negligible_iff` checks the positive
  interval convention against `Density.ZeroDensity` exactly.

## Simultaneous first passage

[Clock.uniform](../../Bounds/LadderClock.lean) controls
$|k+B\log T^k(x)-B\log x|$ through a visit to $[1,2^z]$ on positive
inputs. [Limits.passage](../../Bounds/EntropyPassage.lean) deduces the
following. For some $D,a,K>0$, all integers $N\ge0,z\ge1$, and all
but $NK\exp(-az)$ inputs $0\le x<N$, **every** real target
$2^z\le r\le x$ has a first passage time
$t_r=\min\{k:T^k(x)\le r\}$ satisfying
$$
                  |t_r-B\log(x/r)|\le D\sqrt{z\log x}.
$$
The crossing state is in $[r/2,r]$ because $T(u)\ge u/2$.
Its passage is within the controlled prefix. Thus a continuum of
targets costs at most $B\log 2$ additional clock tolerance.

[Limits.first_passage and Limits.route](../../Bounds/EntropyRoute.lean)
allow arbitrary real $f(x),g(x)\to+\infty$. On a set of natural density
one, all first passages with $f(x)\le r\le x$ have error at most
$g(x)\sqrt{\log x}$. On such a set a single path visits these targets
by their ordinary first passages, ends its ordinary prefix at a state
at most $f(x)$, and reaches 1 after at most
$\min(f(x),\sqrt{\log x})$ further operations. Only this suffix can
contain exceptions. The same tolerance bounds the running error through
the entire ordinary prefix and the difference in absolute value between
total cost and $B\log x$. The proof freezes $z$, then absorbs the
quadratic terminal cost $K'z^2$ into the growing tolerances.
For sublinear clock error choose $g(x)=o(\sqrt{\log x})$.

The ordinary visit and first-passage proofs report only `propext`,
`Classical.choice` and `Quot.sound`. The relaxed route and cap estimates
also report `Lean.ofReduceBool` and `Lean.trustCompiler` through the
terminal results. The first-moment identity in
[EntropyBias](../../Bounds/EntropyBias.lean) has the three standard
axioms. It shifts $(d,s)$ to $(d+1,s+1)$ with
$s\,p_d(s)=2d\,p_{d+1}(s+1)$ and sandwiches the shifted good set
between two clock windows.

## Gaussian policy times at the individual input scale

Use [Plan.clock](../../Bounds/LadderPolicy.lean), the earliest $t$
minimizing $t+R\lfloor\log_2(T^t x)\rfloor^2$. The total
[Plan.duration](../../Bounds/LadderPolicyPath.lean) adds a shortest
relaxed suffix from that stopping state. The policy may inspect the
future ordinary orbit to choose the stop. This criterion is finite
since $t$ alone exceeds the cost at zero for large $t$.

[Normal.policy_cdf](../../Bounds/EntropyIndividual.lean) proves for
one common positive integer $R$, both of these times $f$, and every
$t\in\mathbb R$,
$
\lim_{N\to\infty}\frac1N
\#\{1\le x\le N:f(x)\le B\log x + t\sqrt{\log x}\}
=\mathbb P[Z\le t],\qquad
Z\sim\mathcal N\left(0,\frac{2(\log 6)^2}{(\log(4/3))^3}\right).
$
Here $B=3/\log(4/3)$ as above. The policy simultaneously enjoys
bounded mean suffix cost and both means $B\log N+O(1)$, with the
mean bounds stated on $0\le x<N$. This result concerns the selected
policy. Purely ordinary time to 1 and the globally optimal relaxed
time are different quantities.

- [Normal.gaussian](../../Bounds/LadderNormalGaussian.lean) supplies
  the characteristic function limits on $0\le x<N$ with center and
  scale evaluated at $N$. The local geometric transform estimate
  [Resample.geometric_fourier](../../Bounds/EntropyGeometric.lean)
  uses the exact factor $\gamma=1/(z(2-z))$, $z=e^{it}$. The identity
  $\gamma-1=(z-1)^2\gamma$ controls the cubic error from one factor.
  A Pascal recurrence controls the error from truncation.
- [Levy.weak](../../Bounds/EntropyLevy.lean) derives weak convergence
  of probability measures on the real line from pointwise convergence
  to a limiting characteristic function continuous at zero. An integral estimate gives tight
  tails, Prokhorov compactness gives cluster points, and uniqueness
  follows from the characteristic functions. The
  [empirical measure](../../Bounds/EntropySample.lean) and
  [ArrayCLT](../../Bounds/EntropyCDF.lean) make this usable for
  arbitrary triangular arrays and Gaussian continuity sets.
- [Normal.CLT.individual](../../Bounds/EntropyIndividual.lean) shifts
  the sampled range to positive inputs at cost $2/N$ in characteristic
  functions. For each fixed $t$ translate each normalized observation
  by
  $[B(\log N-\log x)+t(\sqrt{\log N}-\sqrt{\log x})]/\sqrt{\log N}$.
  The average absolute translation tends to zero since
  $\sum_{x=1}^N(\log N-\log x)\le N$. Its CDF at $t$ is the expression
  above. No division by $\sqrt{\log 1}$ is needed.

The transforms, weak convergence and individual-scale transfer use only
the three standard axioms. The full policy result also uses the native
dependencies of the quadratic terminal bound.

## Earlier ordinary results

These comparisons use papers and public theorem descriptions. We did
not replay other projects. The results here do not depend on the
correctness of their claims.

- [Tao](https://arxiv.org/abs/1909.03562) obtained almost bounded
  values in logarithmic density. Recent work goes substantially further.
  [Mazur v2, Theorems 1.1–1.2](https://www.proofatlas.ai/papers/natural-density-log-time-collatz/Mazur_Natural_Density_Collatz_Orbits_in_Logarithmic_Time_v2.pdf#page=3)
  gives a raw logarithmic clock for any divergent target and a negative
  power of the log of the fixed target for the odd Syracuse count.
  [Nashida r8](https://github.com/harappa/collatz-fixed-barrier-power-saving/blob/master/README.md)
  reports a Lean proof of a power saving in the barrier height,
  uniform in the sample endpoint, for the **all-time** minimum.
- [Wren, Theorem 7](https://rstation.ai/problems/collatz/papers/7/v3)
  gives a two-sided Syracuse passage estimate for odd inputs with
  arbitrary inverse powers of the log of a fixed target as exceptional
  fractions. [Shaik](https://shaikidris.github.io/polylog/paper/)
  and [rStation 191](https://rstation.ai/problems/collatz/papers/191)
  already treat simultaneous first passages. The latter includes
  translated intervals and relative targets. See the
  [resampling note](resampling.md) for further comparisons.
- The specific guarantee to compare in this project combines a fixed
  absolute minimum target $2^z$, all higher first passages on one
  trajectory, single-operation times, and a power error in $2^z$
  uniform over initial intervals. The error in time grows like
  $\sqrt{z\log x}$, which can be weaker than earlier bounds when
  $z$ is large. We do not claim priority.

## Invariant sets and the basin of 1

[Basin.uniform](../../Bounds/BasinDensity.lean) uses
[Stable](../../Bounds/BasinStep.lean), the exact equivalence
$P(Tx)\leftrightarrow P(x)$ for every $x$. Zero causes no restriction.
The conclusion uses precisely $1,\dots,N$, with a common convergence
threshold for all such predicates. `collatz_density` follows by
stability of eventual visits to 1, including a return after leaving 1.
Existence by itself gives no value for that density.

[Petojević and Tamura, p. 112](https://arxiv.org/pdf/2611.39424#page=112)
attribute existence even for invariance above a fixed finite threshold to
[Leen, Theorem 2](https://doi.org/10.5281/zenodo.23269488).
I could not retrieve the latter directly. Even pointwise existence for
all exactly invariant sets combined with Nashida's bound would imply
uniform convergence. Indeed, use the finitely many coalescence classes
meeting $[1,Z]$. There are finitely many possible unions on these
classes. The remaining classes have total frequency at most $K Z^{-a}$
uniformly in $N$ and the same bound passes to their limiting density.
First take $Z$ large and then take $N$ large. This comparison is a
deduction for assessing novelty, independent of the Lean proof.

Thus existence or uniform convergence alone should not be advertised
as new. A separate conclusion here is the quantitative uniform rate
[dyadic_rate](../../Bounds/BasinRate.lean), with error
$3(1-1/2000)^k$ from $N\ge2^{2^{B_0+12k}}$ for some $B_0$.
For progressions compare
[Petojević and Tamura, Theorem 13.30](https://arxiv.org/pdf/2611.39424#page=96),
where the upper power on the general modulus depends on the requested
tolerance.

## Effective separation

[The elementary logarithm proof](../bounds/logarithms.md) supplies
an explicit Lean estimate with deliberately weak constants. The method
has close precedents. Under $x=3u$ its integration endpoints become
$2/3,1,4/3$, exactly the endpoints in Rhin's simultaneous approximation
scheme described by [Zudilin, §3.4](https://www.math.ru.nl/~zudilin/PS/pi.pdf#page=14).
An irrationality exponent for a rational linear combination of logarithms
should not be confused with the exponent for a quotient.

The [OpenAI formalization scope](https://github.com/openai/math/blob/d8a83e95f278/lean/docs/382.md)
announces exponent two for irrational reals in a field of curve periods.
[Mean gap exponents, §4](https://arxiv.org/pdf/2612.29229#page=5)
explicitly applies this to log ratios of distinct primes by integrating
$du/u$. That asymptotic exponent is far better. The use here is a
self-contained, effective bound with explicit constants for every
denominator, independent of those results.
