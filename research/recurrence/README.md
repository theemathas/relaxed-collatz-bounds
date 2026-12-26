# Recurrences, interpolation, and the cost of sparse exceptions

These notes form several independent arguments. The [formalization
map](../../LEAN.md) identifies the statements checked in Lean. All
other results here are mathematical drafts, including computational
studies with reproduction instructions. No proof or disproof of the
uniform logarithmic bound is claimed.

Write $L=\log_2 n$ for a single starting point,
$\alpha=\log_2 3$ and $\beta=1-\alpha/2$. Here $a,b$ usually count
ups and halvings, respectively. The normalized offset $C$ and ratio
$R$ of a path ending at $y$ satisfy $Ry=n+C$, $R=2^b/3^a$.

## Uniform costs

1. [Offset](offset.md) bounds $C$ by an absolute multiple of the best
   ratio attainable within the same halving budget. It uses the
   [historical descent construction](../initial/Proof.md) and its
   quadratic consequence, now formalized.
2. [Safety](safety.md) reduces the uniform logarithmic bound to
   $\liminf_q m_q^{1/q}>3$, where $m_q$ is the minimum over all
   starts of the maximum $2^b y$ with exactly $q$ ups. It also
   recovers shortest length up to $O(1)$ from a first failed test.
   These two comparisons have Lean proofs.
   [The finite obstruction](sharp.md) rules out the sharper proposal
   $m_q=4^q$ in general by proving that **every** solution from
   $17895$ uses $b<2a$. [Charge](charge.md) compares the minimum
   of $2a-b$ with shortest length, even with a hard exception cap.
3. [Envelope](envelope.md) considers the best $C+R$ through exactly
   $b$ halvings. Strict increases have uniformly bounded ratios
   bounded away from one. The resulting bounded-digit recurrence
   gives a necessary and sufficient linear-sum test for long
   valuations. [Experiments](experiment.md) on it and on the
   historical one-digit recurrence show why two possible exact
   shortcuts fail. See also the [slow-prefix counts](../audit/entropy.md).
4. [Interpolation](ladder.md) with [moment minors](moment.md) gives
   $\tau(n)\ll L^2\ln\ln L/\ln L$ for sufficiently large $n$.
   It uses the sparse sums of the descent, independently of the
   offset estimate. The [reverse proof](../reverse/proof.md)
   gives the same bound from 1 to any positive target prime to 3.
   [Local rank defects](ranks.md) give a **conditional** route to
   a power saving using a different estimate on geometric samples
   with holes. No mechanism so far forces all the needed ranks to
   agree. The unconditional theorem there is a necessary condition
   on any family of unusually long sparse blocks.

## Random low bits and exception budgets

The following sequence leads to an exact leading constant in a
sublinear regime. An exception is an up on an even input.
At first fix the halving horizon $t$ and expose $t$ unbiased
binary digits of the initial point, lowest first. No terminal
target is imposed.

* [One exception](one-exception.md) gives a policy with expected
  saving of order $\sqrt t$ in upward count. [Merge](merge.md)
  controls families of ordinary trajectories. [Aggregation](aggregation.md)
  combines marked cuts and family estimates to bound the optimum
  saving with $e$ exceptions on the scale $\sqrt{t(1+e)}$.
* [Bracket](bracket.md) controls cross-variation between separated
  ordinary trajectories. [Frontier](frontier.md) gives joint
  convergence for fixed budgets to Brownian last passage.
  [Brownian estimates](brownian.md) include the random-matrix input.
  [Sharp finite bounds](sharp-finite.md) bootstrap this to a saving
  $(1+o_P(1))\sqrt{te}$ when $e\to\infty$, $e=o(t)$ and give
  the small-rate coefficients for the [speed curve](../speed/tradeoff.md).
* For integer inputs uniform on $[2^L,2^{L+1})$, let $\tau_E$
  be the minimum length to 1 with at most $E$ exceptions, allowing
  infinity. [Lower](variable-lower.md) and [upper](variable-upper.md)
  estimates first give two-sided bounds. The [sharp lower](sharp-lower.md)
  and [sharp upper](sharp-upper.md) arguments give, for $E\to\infty$,
  $E=o(L)$,
  $$
       \tau_E=\frac{3L}{2-\alpha}
              -\left(\frac{1+\alpha}{\beta^{3/2}}+o_P(1)\right)
               \sqrt{LE}.
  $$
  The terminal stage uses the [ordinary timing estimates](../audit/timed.md).
  The fixed-budget limit on low bits alone gives no claim about
  reaching 1 with a fixed exception budget.

## Sparse progressions

Here $n=My+d$ with $H\le y<2H$ uniform integral, $0\le d<M$,
$L=\log_2(MH)$ and $H\ge2^{\delta L}$. Outside a fixed finite
set of primes containing 2 and 3, the part of $M$ is at most
$H^{1-\delta}$, with $\delta>0$ fixed. The main extra input is
the $S$-adic Subspace Theorem.

* [Forward](progressions.md) and [reverse](reverse-progressions.md)
  optimal speeds include the explicit cost of the prescribed binary
  or ternary prefix. The reverse proof also gives a uniform bound
  at **every** exact inverse-up horizon. These notes imply worst-case
  excess at least $1/\ln2+1/\ln3$ above each typical directional
  coefficient per natural logarithm. For nearly equal endpoint
  pairs the two excesses can occur together.
* [Triple coalescence](triple.md) allows simultaneous transfer of
  a family of ordinary trajectories. [Timed minima](ordinary-progressions.md)
  and [sharp savings](sparse-progressions.md) extend the ordinary
  clock tails and sublinear-budget formula respectively to all such
  progressions with odd $M$. For even $M$ see their precise prefix
  qualifications. In particular for any growing sublogarithmic
  exception cap the worst-case limsup of length per natural logarithm
  is at least $3/\ln(4/3)+1/\ln2+1/\ln3$, allowing infinity.

* [Constrained prefixes](prefix.md) separate a hard initial cap
  from the terminal policy. They relate typical costs to ordinary
  dynamics at fixed signed starting points, with finite checks in
  [negative.py](negative.py).

## Questions to resume

* Can one rule out the [rank failures](ranks.md) by changing the
  short-relation threshold on nested dense subsets? A fixed basis
  need not survive deletion even when the deleted fraction vanishes.
* [Polynomial rigidity](rigidity.md) gives a second **conditional**
  route to a power saving. A general principle about approximate
  polynomial values with small common denominators would suffice.
  Exact interpolation already fails for alternating residues.
* Can [bounded digits](envelope.md) be exploited to bound repeated
  long exact valuations, or does the one-digit test already
  characterize the linear-cost problem? Only its necessity is proved.
* The finite-horizon Brownian limit leaves open fluctuations when the
  budget grows and the distinction between a fixed exception cap
  and a slowly diverging one at the terminal target.
