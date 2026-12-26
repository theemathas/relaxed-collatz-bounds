# Simultaneous optimization under a hard exception cap

[Charge](charge.md) considered simple optimizers. The following extension
has a Lean proof, including the single-operation costs and exception
accounting. It also covers paths for which no single scalar objective
has been specified.

Fix any positive endpoints $x,y$. Write $a,b,e$ for the numbers of ups,
halvings and even-input ups. Put $P=2a-b$. A trace is **efficient** here
if no strictly shorter trace with the same endpoints weakly decreases
all of $a,b,e,P$ at once. Equivalently, we retain all count triples that
are undominated for these four costs, allowing ties in length. This
definition allows an exception count larger than necessary for a fixed
pair $(a,b)$, since such a tie does not reduce the length.
See [Trade.lean](../../Bounds/Trade.lean) and
[DensityTrace.lean](../../Bounds/DensityTrace.lean).

## Uniform conclusions

* **Every efficient path** is within an absolute additive constant of
  all four separate minima for $a,b,a+b,P$ under its own cap $e$.
  More precisely, if a competitor uses $i,j$ operations of the two
  types and at most $e$ exceptions, then
  $a\le i+C,\ b\le j+C,\ a+b\le i+j+C,\ 2a-b\le 2i-j+C$.
  This is [Trade.pareto](../../Bounds/TradePareto.lean).
* Under **any feasible cap** $E$, let $P_E$ be minimum charge and
  $T_E$ minimum length. With $\alpha=\log_2 3$,
  $$
     0\le (2-\alpha)T_E-3\log_2(x/y)-(1+\alpha)P_E\le C'.
  $$
  One efficient minimum-charge witness comes within a bounded additive
  error of the three other minima under $E$. If the inputs to every
  operation on such a witness are above an absolute threshold, it
  achieves **all four minima exactly**, even compared to paths visiting
  small states. These are the results cost_formula, simultaneous and
  exact_above in [TradeCharge.lean](../../Bounds/TradeCharge.lean).
  The formula in Lean is multiplied by $\ln 2$.
  [TradeMinimum.lean](../../Bounds/TradeMinimum.lean) proves existence
  including the tie break for charge.
* For **every efficient path**, every $H\ge0$ and operation inputs $z_t$,
  $$
          \sum_{t:\ z_t\ge 2^H} z_t^{-1} \le C'' e^{-H/100}.
  $$
  The sum excludes the final state. This is
  [Trade.reciprocal](../../Bounds/TradeReciprocal.lean).
  In particular it applies to every ordinary finite simple trajectory,
  since with zero exceptions there is just one next operation.

The constants are independent of the endpoints, length and cap. No
existence claim under a fixed cap is implicit. The zero-cap case does
not prove ordinary Collatz convergence.

## Why the estimates hold

An exception has input at least two, so the up multiplies the state by
at most $7/2$ instead of the universal bound four. Since $(7/8)^8<1/2$,
$$
             2^{8b+e}y^8\le 2^{16a}x^8.
$$
Consequently every closed path has nonnegative charge. Efficient paths
cannot repeat a state, and all their segments are efficient.
[TradeRoute.lean](../../Bounds/TradeRoute.lean) makes the indexing and
splicing precise.

Between two visits to $[2^h,2^{h+1})$ we have
$a\le b+1$ and $8b+e\le16a+8$. If $e$ exceeds a sufficiently large
constant times $(h+1)^2$, all four costs exceed those on a quadratic
replacement, violating efficiency. If the second endpoint is divisible
by three, only halvings were possible on the segment anyway.

Label visits immediately before the cutoff of an exception-free window
by their cumulative exception count relative to the first visit, and
time modulo $2h+1$. This uses $O((h+1)^3)$ labels. More precisely
this labels visits with no later visit at the same exception count
at distance at least $2h$. The remaining visits have room for $h$
ordinary shortcuts. By the exact exponential moment on an octave,
the starts with more than $3h/5$ odd bits contribute at most
$3\cdot 2^h\exp(-h/50)$ visits. Each other visit can be labelled by the
number of odd bits and the endpoint after its $h$ shortcuts, which is
less than $3\cdot3^{\lfloor3h/5\rfloor}$. Two such labels cannot be
equal unless the indices agree, by simplicity and the exact elapsed
length. See [TradeWindow](../../Bounds/TradeWindow.lean),
[TradeVisits](../../Bounds/TradeVisits.lean) and
[TradeGeometric](../../Bounds/TradeGeometric.lean). Divide by $2^h$
and sum the geometric bound.

The logarithmic error
$D=\ln y-\ln x-a\ln 3+b\ln 2$ is nonnegative, and bounded by the
reciprocal sum. Thus $\ln(4/3)a=P\ln 2+\ln(x/y)+D$ determines the up
count to within a universal constant on efficient paths.
[TradeGap.lean](../../Bounds/TradeGap.lean) proves this estimate by
telescoping one operation at a time. For minimum charge it also gives
one-sided count comparisons against arbitrary paths. When
$2D<\ln(4/3)$, integrality gives the exact comparison.

For the stronger claim about every efficient path, first shorten the
competitor while weakly decreasing all its costs until it too is
efficient. If our charge is no higher, use the one-sided bounds. If
our charge is higher, at least one of the two operation counts cannot
be higher, by efficiency. The logarithmic relation bounds the excess
of the other count. For the charge excess apply the one-sided bound in
the opposite direction to the halving count. All constants are
absolute.

## Trust

The local comparisons and the finite counting argument use only the
standard logical axioms. The uniform statements use existing native
certificates through the quadratic all-pairs theorem. No new native
computation is involved in this proof. See [Audit.lean](../../Audit.lean).
Related prior work and the sign convention for charge are discussed
in [the earlier manuscript](charge.md).
