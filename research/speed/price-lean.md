# The cost of a hard exception cap

This records the proved Lean version of the limiting tradeoff.
All speeds here are per **natural logarithm**, including the
exception budget $\rho$. The earlier [proposal](tradeoff.md)
uses base two and a rescaled price.

For $t\ge0$ let $A^t_b(x)$ be the minimum of $a+te$ for a word
with $a$ ups, exactly $b$ halvings, and $e$ ups on even inputs.
Let $\mu(t)$ be the infimum over positive integers $b$ of
$\mathbb E A^t_b/b$, for $x$ uniform in $[0,2^b)$.
Define $s(r)$ for $r\ge0$ as the unique positive solution $C$ of
$$
        \mu\left(\frac r{1+C\ln 3}\right)
                =\frac{C\ln 2-1}{1+C\ln 3}.
$$
Define
$$
                  f(\rho)=\sup_{r\ge0}(s(r)-r\rho).
$$

## Theorems

* For $r\ge0$, the minimum of total length plus $r$ times the
  number of exceptions, divided by $\ln x$, converges in natural
  density to $s(r)$. See [Price.speed_tails](../../Bounds/PriceLimit.lean)
  and [Price.speed](../../Bounds/PriceSpeed.lean). At $r=0$
  this is [the unrestricted speed](lean.md).
* For **each fixed** $\rho>0$, the minimum length to 1 within
  $\lfloor\rho\ln x\rfloor$ exceptions, divided by $\ln x$, converges
  in natural density to $f(\rho)$. A missing path counts as infinite.
  See [Budget.speed_tails and Budget.typical](../../Bounds/BudgetLimit.lean).
* Both results have the following tails for every fixed positive
  error tolerance $\epsilon$. For all sufficiently large $N$, at most
  $N^{1-c}$ inputs below $N$ meet the limit coefficient minus $\epsilon$,
  and at most $N\exp(-c'\sqrt{\ln N})$ fail to meet the coefficient
  plus $\epsilon$. Here $c,c'>0$ may depend on the price or cap and
  the tolerance. The formal statements use existence of a path
  meeting the indicated inequalities. [Rare](../../Bounds/DensityRare.lean)
  uses half-open intervals starting at zero.
* $s$ increases strictly to $B=3/\ln(4/3)$. The function $f$ is
  convex and nonincreasing. It is strictly below $B$ for every
  $\rho>0$, with limit $B=f(0)$ at zero. This last statement concerns
  the family of constants. It gives no hard zero-exception upper
  bound on paths to 1.

## From the dyadic cost to a price per exception

[The minimizing trace](../../Bounds/PriceMeanCost.lean) can be
selected to end at its last halving. This makes its exception count
as well as its up count a function of just the first $b$ bits.
A trailing up could use an extra bit. The ordinary policy gives
$0\le A^t_b\le b$. Concatenation, exponential moments and monotonicity
give a uniform small-probability window below $\mu(t)$, as in
[the unpriced proof](lean.md). See
[PriceExponential](../../Bounds/PriceExponential.lean) and
[PriceWindow](../../Bounds/PriceWindow.lean). The function $\mu$ is
concave, 1-Lipschitz and increasing. At every finite price the
[negative cycle shortcut](../../Bounds/PriceMeanPattern.lean)
on a suitable low-bit residue gives $\mu(t)<1/2$. The entropy bound
on sparse exceptions gives $\mu(t)\to1/2$, so the increase is strict.
See [PriceMeanShape](../../Bounds/PriceMeanShape.lean).

For $0<p<\mu(t)$, the probability of $A^t_b\le pb$ is exponentially
small in $b$. To adapt the first-passage proof, use the score
$b'-\lceil c(a'+te')\rceil$ at cumulative counts $(a',b',e')$,
where $p<1/c<\mu(t)$. Record both monotone counters $f_i,g_i$
for ups and exceptions. We have
$0\le g_j-g_i\le f_j-f_i$ for $i\le j$. The increase of the ceiling
is at least $2(f_j-f_i)$, so the same strict offset bound works.
The [priced restart](../../Bounds/LadderPriceRecordVerified.lean)
from a coarse up count $u$ charges at most
$$
              f_j-u+t(g_j-g_i+f_i-u+1).
$$
The extra one allows for the second restart target. Coarsen both
counters in the [tests](../../Bounds/PriceActive.lean).
The [counting argument](../../Bounds/PriceCount.lean) uses two subset
codes instead of one. The ceiling changes by at most $C_1 n$ if
both counts change by at most $n$, with $C_1=\lceil 2c(1+t)\rceil$.
Using $2C_1+4$ chunks of lookahead leaves enough space to absorb the
added price at restart, as checked in [PriceFrame](../../Bounds/PriceFrame.lean).
This gives [Price.under_bound](../../Bounds/PriceTilt.lean).

For a word put $G=b\ln 2-a\ln 3$, its logarithmic gain. The identity
$$
 a+b+re-CG=(1+C\ln 3)\left(a+
       \frac{r}{1+C\ln 3}e-\frac{C\ln 2-1}{1+C\ln 3}b\right)
$$
maps the dyadic comparison to actual path cost. The
[lower transfer](../../Bounds/LadderPriceLower.lean) uses crossings
to test a multiplicative part of the gain. The
[upper transfer](../../Bounds/LadderPriceUpper.lean) uses the
simultaneous policy result below. The comparison is strict on either
side of the unique solution by monotonicity and continuity.

## Policy mixing and the hard cap

For a finite [policy](../../Bounds/Budget.lean) write $\ell,z,g$
for its expected length, exceptions and gain. The
[support test](../../Bounds/BudgetSplit.lean) gives $s(r)<C$
exactly when some policy has $\ell+rz<Cg$.
If $f(\rho)<C$ with $\rho>0$ then some policy meets **both**
$\ell<Cg$ and $z<\rho g$. To see why, suppose otherwise.
In the coordinates $d=\ell-Cg$ and $h=z-\rho g$, every policy
with $h<0$ then has $d\ge0$. Such policies exist by ordinary
halving blocks. Any policy with $h>0$ must have $-d/h$
at most the infimum of the ratios $-d'/h'$ on the $h'<0$ side,
since otherwise the two policies could be combined in a rational
proportion making both coordinates negative. The same mixing
argument handles $h=0,d<0$. This infimum is a nonnegative separating
price, contradicting the strict support test. Repetitions and
[concatenation](../../Bounds/BudgetPolicy.lean) realize the needed
rational proportions by addition of expectations. See
[BudgetDual](../../Bounds/BudgetDual.lean).

[Budget.upper](../../Bounds/BudgetUpper.lean) uses a policy with
strict slack, bounding the probabilities of both types of failure
by exponential moments and then applying the usual record transfer
and quadratic finish. For the lower tail take a single price $r$
with $s(r)-r\rho>C$ and use the corresponding lower price theorem.

## Checks

Run `lake build Bounds.BudgetLimit` after the usual setup.
The arguments giving the shapes of the curves require only the
standard logical axioms. The quantitative tails inherit native
checks through the restart and path certificates. For the scale
of the saving near zero see [the one-exception construction](single.md),
[ordinary coupling](coupling.md) and [aggregation](aggregate.md).
