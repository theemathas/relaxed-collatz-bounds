# Research handoff, 26 December 2026

**Start with the [current handoff and Lean results](SESSION2.md).**
The original handoff below describes the first session, ending at
`d8c6ea60cdfcc4ea44dc1422e0b8a3d9539bb108`. Several of the upper
bounds, formalization statuses and next steps have since changed.

## Status at the end of the first session

The uniform logarithmic question remains open in this project.
The strongest **Lean-checked upper bound** is quadratic in bit length.
The strongest **manuscript upper bound** saves a factor of
$\ln L/\ln\ln L$ over that, where $L$ is bit length. This factor
still grows more slowly than every positive power of $L$. The
probabilistic results below do not supply a worst-case upper bound.

All notes linked below except the historical draft are from this
session. They are preliminary mathematical work. Treat the long
arguments outside Lean, especially the limiting laws, as candidates
for independent review before dissemination. Rankings below are
suggestions for further work. See [related work](literature.md) for
sources and limits on priority claims and [the log](PROGRESS.md) for
chronology. The upstream revision used throughout is
[c647b37](https://github.com/Leeham06972452/relaxed-collatz-conjecture/tree/c647b37ea852839c70535d32f80eba1755bf1cbe).

Write $a,b$ for numbers of ups and halvings, respectively. The
length is $a+b$. An exception is an up on an even input. Set
$\alpha=\log_2 3$ and $\beta=1-\alpha/2$. A unit is a positive
integer prime to three. Write $d(n,w)$ for minimum length,
$\tau(n)=d(n,1)$, and $\tau_E$ for the latter minimum with at most
$E$ exceptions, taking $+\infty$ on failure.

## 1. Audit and formal results

* Read the [historical draft](initial/Proof.md) together with
  [the independent review](audit/README.md). The five proposed
  conclusions survived review under their stated inputs. Two details
  to keep explicit are that the initial lift test need only hold for
  the shadows emitted by the same covering tree, and that the
  Subspace Theorem in the little-oh proof is used with each block
  size **fixed** before taking a limit. The finite checks use
  exact arithmetic or conservative rounding. Signed comparisons
  are lifted at the full halving precision, with seven further bits
  retained where a window row is still needed. The review also
  explains why the density argument works at the first bad stage
  without an independence assumption there.
* See [Lean build and trust](../LEAN.md) and [audit](../Audit.lean).
  The project reuses upstream Step and Runs and proves exact length
  equivalence. Bounds.descent gives $2001y\le2000x$ in at most
  $11\,000\,000\,000\lfloor\log_2 x\rfloor$ steps for $x\ge50000$.
  Bounds.tau_quadratic gives the all-input bound with an existential
  constant. Bounds.Inverse.quadratic and Bounds.all_pairs_quadratic
  cover arbitrary positive starts and unit targets. No outstanding
  finite hypotheses, admissions or custom axioms. Native evaluation
  is used six times locally and once upstream. The finite certificate
  generators need not be trusted. The final declarations use at most
  propext, Classical.choice, Quot.sound, Lean.ofReduceBool and
  Lean.trustCompiler.
* In the signed system $x\mapsto3x+c$ and exact halving with
  $\gcd(|c|,6)=1$, positive endpoints, $2x+c>0$ and $3\nmid y$,
  Bounds.Signed.reach_iff proves that reachability through positive
  integers is equivalent to $c\mid2^b y-3^a x$ for **some**
  $a,b\ge0$. It does not prescribe those counts. The
  [signed extension](reverse/universal.md) gives a quantitative
  argument and a typical-speed transfer outside Lean.

## 2. Uniform cost and the remaining arithmetic problem

**Suggested first reading.** [Path input](bounds/halving.md#path-input)
then [ladder](recurrence/ladder.md) and [moment](recurrence/moment.md).
For the other direction read [reverse](reverse/proof.md).
These imply, for positive endpoints and a unit target,
$$
   d(n,w)\ll L^2\frac{\ln\ln L}{\ln L},
   \qquad L=\log_2\max(n,w)\ \text{sufficiently large}.
$$
Targets divisible by three admit only pure halving paths. The reverse
construction uses doubling and $z\mapsto(z-1)/3$ and has its own
ternary local cover and displacement rule. The signed extension
above has the same large-$L$ estimate with constants depending on $c$
when applicable.

Here is the forward argument in brief. Group about $\sqrt L$
constant-factor decreases. At bit length $X$ and block complexity
$M\asymp\sqrt L$, after clearing a fixed denominator, the halving
count $B$ satisfies
$$
 x+\sum_{i\le s} c_i2^{b_i}/3^{a_i}\equiv0\pmod{2^B},\qquad
 s\le M,\quad |c_i|\le2^M,\quad |b_i-\alpha a_i|\le M .
$$
Smaller $X<L^{4/5}$ can be handled by the direct descent bound.
If $B$ is too large, most positions are far from the $b_i$. On a
suitable arithmetic progression of such positions one obtains
geometric samples $T r^j$ close to multiples of $2^K$ for
$r=3^t/2^v$ close to one and $K\asymp X\ln\ln X/\ln X$. Only a
dense subset of the sample indices is available. Use an integer
polynomial supported on that subset with a high order zero at one.
To keep coefficients small, estimate the maximum divided by the
gcd of all maximal binomial minors using an elementary large sieve.
An interpolation inequality for successive moments prevents all
the weighted sums from staying small unless the polynomial vanishes.
This yields $B\ll MK$. The product of ratios is greater than one,
so the up count is also $O(B)$. The reverse case swaps the primes.

**A second route.** Let $G_q(n)$ be the maximum of $2^b y$ over
all paths from $n$ to $y$ with exactly $q$ ups. Set
$m_q=\min_{n\ge1}G_q(n)$. [Safety](recurrence/safety.md) and
Bounds.uniform_iff_growth give
$$
    \tau(n)=O(\ln n)\quad\Longleftrightarrow\quad
                    \liminf_{q\to\infty}m_q^{1/q}>3.
$$
[Offset](recurrence/offset.md) bounds normalized offsets by a
constant times the largest ratio attainable at the same halving
budget. Consequently, if $Q$ is the first $q$ with
$G_q(n)\ge 2^{\lceil\log_2(2n3^q)\rceil}$, then
$\tau(n)=\log_2 n+(1+\alpha)Q+O(1)$, also checked in Lean.
The historical one-digit sum is necessary (Bounds.Auxiliary.forced_lt).
The [bounded-digit variant](recurrence/envelope.md) instead gives
a necessary and sufficient linear-sum criterion. It measures the
intervals between strict increases of the best normalized offset
plus ratio. Sufficiently long intervals have lengths exactly
$v_2(X_i+u_i)$ for bounded positive integer digits $u_i$.

**Under arbitrary caps.** The [charge comparison](recurrence/charge.md)
shows that for feasible endpoints and a cap $E$, the shortest length
is within a universal additive constant of
$$
 \frac{3\log_2(n/w)+(1+\alpha)\min(2a-b)}{2-\alpha},
$$
where the minimum uses the same cap. It exploits the sparsity of
small states on simple optimizers and the quadratic pair bound.
It gives no feasibility guarantee.

## 3. Optimal speeds and the cost of exceptions

All results in this section are manuscripts. The finite restart
lemma in the first proof is checked in Lean as Bounds.restart.

1. [Forward](speed/proof.md). For $A_b(x)$ the fewest ups through
   $b$ halvings on uniform low bits, put $\mu=\inf_b\mathbb E A_b/b$.
   In natural density $\tau(n)/\ln n\to c_*=(1+\mu)/(\ln2-\mu\ln3)$
   with $4.4<c_*<5.469$. For any fixed positive tolerance the lower
   exceptional count up to $N$ is $O(N^{1-c})$, the upper one
   $O(N\exp(-c'\sqrt{\ln N}))$, for some $c,c'>0$. Repeating finite
   policies gives the upper direction. The main difficulty is a
   path allowed to use information arbitrarily far ahead. Many
   strict records admit a restart with bounded shifts, using two
   possible targets and a finite cover. This bounds the lower
   deviations for the minimum over all paths.
2. [Forward tradeoff](speed/tradeoff.md). A closed convex set
   of mean policy costs per unit of gain determines optimal speeds
   for every fixed positive budget per bit. Dual penalties give
   computable lower bounds. Continuity at budget zero does not
   prove ordinary Collatz. [Density](audit/density.md) proves the
   proposed one-bit corollary, with the leading constant
   $3/\ln(4/3)$ per natural logarithm and all exceptions confined
   to a terminal $o(\ln n)$ steps. The same leading constant is
   necessary in density with any sublogarithmic exception cap.
3. [Sparse-budget dependency map](recurrence/README.md#random-low-bits-and-exception-budgets).
   For uniform $n\in[2^L,2^{L+1})$, integer $E\to\infty$ with
   $E=o(L)$, the [lower](recurrence/sharp-lower.md) and
   [upper](recurrence/sharp-upper.md) arguments give
   $$
     \frac{3L/(2-\alpha)-\tau_E(n)}{\sqrt{LE}}
         \ \longrightarrow\ \frac{1+\alpha}{\beta^{3/2}}
         \qquad\text{in probability}.
   $$
   The central intermediate result is a
   [Brownian last-passage limit](recurrence/frontier.md) at fixed
   budget for unbiased bits. It uses coalescence, the bracket bound
   for separated paths and the [random matrix input](recurrence/brownian.md).
   Recursive record splits give enough uniformity for growing budgets.
   Transferring to actual integers with a terminal target also needs
   the [ordinary timing argument](audit/timed.md). A fixed budget in
   the finite model does not give that budget for reaching 1.
4. [Reverse speed](reverse/speed.md) and
   [reverse tradeoff](reverse/tradeoff.md). For every fixed positive
   source $w$, $d(w,x)/\ln x\to c_{\rm rev}$ in density among units.
   In this direction there is a positive critical rate $\rho_*$
   of exceptions per **target bit**. Exact [finite bounds](audit/reverse.md)
   give $3.186<c_{\rm rev}<3.89$ and $0.245<\rho_*<0.375$.
   Above the rate there is a finite typical speed under the hard cap.
   For each $0\le\rho<\rho_*$ there is $\eta>0$ so that, except for
   $O(N^{1-\eta})$ unit targets in $[N,2N)$, **no** positive source
   $w\le N^\eta$ can reach the target in $N^\eta$ steps or less
   with at most $\rho\log_2 x$ exceptions. The
   [long-excursion proof](reverse/power.md) counts the last part
   before a gain record, retaining a factor from the gain that
   compensates for the larger range of possible starting states.
   Equality at the threshold and subcritical reachability without
   a length restriction remain open.
5. [Pairs and loops](reverse/distances.md). A linear forms estimate
   forces a polylogarithmically small intermediate unit on each
   shortest nonempty loop at a large unit $n$. Its length differs
   from $d(n,1)+d(1,n)$ by $O(F(\ln\ln n))$, where
   $F(t)=t^2\ln\ln t/\ln t$ for large $t$. Hence the typical
   coefficient per $\ln n$ is $c_*+c_{\rm rev}$. The same note
   gives affine-pair tests and a formula for allocating exceptions.

## 4. Related results and limitations

* [Progressions](recurrence/progressions.md) transfers the speed
  results even with specified long prefixes of low bits. The
  additional input is the fixed-dimensional $S$-adic Subspace
  Theorem. Taking binary prefixes equal to $-1$ gives
  $\limsup \tau(n)/\ln n\ge c_*+1/\ln2+1/\ln3>6.75$.
  See [the map](recurrence/README.md#sparse-progressions) for
  reverse, ordinary and sparse variants.
* [Fixed caps](recurrence/prefix.md) recover the least exception
  count for any fixed positive $d$ from a limiting coefficient on
  integers $2^B y+d$ with $B=\lfloor\theta L\rfloor$ and $y$
  uniform in $[2^{L-B},2^{L-B+1})$. For any one fixed $0<\theta<1$,
  ordinary Collatz is equivalent to the ordinary time to $[1,L]$
  divided by $L$ tending in probability to $3/(2-\alpha)$ on these
  families for **every** fixed positive $d$. There is an explicit
  positive gap in the alternative. This formulation still involves
  arbitrarily large inputs in each progression.
* [An ordinary-prefix policy](audit/optimal.md) strips powers of two
  then minimizes $j+(1+\lfloor\log_2 C^j(x)\rfloor)^2$ along the
  ordinary orbit of the resulting odd $x$, with least minimizing $j$.
  The final relaxed suffix length $R$ has uniformly bounded
  $\mathbb E\exp(c\sqrt R)$ for a positive constant on uniform
  $n\le N$. The full policy has a Gaussian limit with Kolmogorov
  error $O(1/\sqrt{\ln N})$. This result concerns a specific policy. Fluctuations
  of the optimum remain open. Read [resampling](audit/resampling.md)
  first for the use of Tao's Fourier estimate. See also
  [coupling](audit/coupling.md), [deviations](audit/rate.md)
  and [translated intervals](audit/translated.md).
* [Normal inputs](audit/normal.md) and [entropy](audit/entropy.md)
  concern infinite digit strings. Even computable normal binary and
  ternary strings can have sublinear maximum gain. This rules out
  an inference from mere digit frequencies. No superlogarithmic
  lower bound on ordinary positive integers follows.

## 5. Experiments and reproducibility

Use the repository root and an external, built checkout at the
pinned revision. See [LEAN.md](../LEAN.md) for setup, cache
invalidation and the exact build commands, and the
[audit commands](audit/README.md#reproduction) for the historical
verification. Use Python with assertions enabled. Keep generated
witnesses, executables and large outputs untracked.

| Check | Scope and outcome |
|---|---|
| [Local and strip checkers](audit/README.md) | 483,091 local words and 3,259 shadow leaves, 148 replacement leaves and all fixed-depth means through 27 bits |
| [Reverse descent](reverse/proof.md) | 17,822 local and 538 shadow leaves plus a separate interval verification |
| [Restart](speed/proof.md) | 1,024 rows, only 0, 227 and 512 may be missing, and the second target avoids them |
| [Forward numerical bounds](audit/canonical.md) and [reverse bounds](audit/reverse.md) | Weighted automata and finite policies give rigorous rational inequalities, subject to the checker arguments |
| [17895](recurrence/sharp.md) | Exact meet-in-the-middle exclusion plus explicit path. Every solution has $b<2a$ and $\tau(17895)=110$. Thus $m_q<4^q$ for all $q\ge74$. This also rules out the coefficient $3/\ln(4/3)$ as an all-input bound without additive error |
| [Negative prefixes](recurrence/prefix.md#3-negative-representatives) | Exact closure of the sign-reversed ordinary process with up to six exceptions from 1. At cap six it has 360,284 states, with least cycle up/halving ratio $7/11$ |
| [Recurrence sample](recurrence/experiment.md) | All odd starts below $2^{28}$, maximum one-digit sum 78 first at 264821245. All low-bit residues through 23 bits for the envelope. The optimizers first disagree at depth 8, and strict increases before exhausting valuation occur at depth 12 |
| [Normality illustration](audit/normal.py) | Finite example generation only. Normality and asymptotic zero gain require the separate proof |

The 28-bit maximum forces at least 79 halvings for every solution
from that particular start. It gives no uniform estimate. The two
small envelope counterexamples rule out the most direct shortcuts.

## 6. Where to resume

1. **Power saving.** Try to prove the [rank criterion](recurrence/ranks.md)
   on overlapping dense samples or the approximate
   [polynomial rigidity statement](recurrence/rigidity.md).
   The latter would give $O(L^{2-1/64})$. This is a conditional
   implication only. First investigate the special samples actually
   produced by legal paths. The full abstract rigidity principle
   may be too strong. Exact interpolation already fails by an
   alternating binomial discrepancy. An earlier
   [nonvanishing problem](bounds/gap.md) and
   [two incomplete constructions](audit/attempts.md) describe
   additional obstacles.
2. **Geometry of the exponents.** Near an arithmetic grid,
   [this argument](bounds/grid.md) gives a linear block bound.
   A [second approach](bounds/near-ratio.md) uses two bounds for
   short integer recurrences and a linear form estimate. It suffices
   to miss one fixed-proportion arc modulo a period comparable to
   $X$. Bare counting guarantees only a gap of order $X/M$.
   The resulting fourth-power loss in $M$ is too large. A structural
   restriction on legal shifts or a robust rank estimate would matter.
3. **Logarithmic bound.** The extremal growth test and bounded digits
   describe the exact issue without growing-dimensional Diophantine
   assumptions. Work on long exact valuations jointly. Stripping
   every factor of two greedily leads back to a strong ordinary
   Collatz question. A finite descent cover with no shadow mechanism
   also fails at the signed input $-1$.
4. **Review and formalization.** A useful independent review would
   reconstruct the geometric-sample interpolation and sparse input
   in isolation, then validate the restart and first-bad-stage
   estimates. For probability specialists, check the martingale
   brackets and fixed-budget limit before using the sparse-budget
   asymptotics. Verify the joint resampling step separately. In
   Lean, extract the sparse expansion from the descent proof or
   formalize the finite-horizon optimization and restart count.
   Results depending on the Subspace Theorem, Tao's Fourier bound or
   random matrix inputs are less immediate formalization targets.

All results are local. The external project, its input tables and
installed dependencies are excluded from the Git history of these
changes. The untouched historical draft remains in its original
directory.
