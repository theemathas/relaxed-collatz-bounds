# Finite certificates for all three speed functions

The namespace is `Bounds.Price.Certificate`. For a full replay use

```sh
lake --no-cache build Bounds.LadderPriceBudget
```

All the tests below are executable Boolean predicates on finite data.
All thresholds are rational. The quantifiers over input residues in
the tests range over explicit finite sets. Enumeration eventually
finds successful certificates at every requested positive rational
precision. The bounds on the work per candidate do **not** imply a
practical algorithm. No sample invocation is used as a proof.

* `verify t ε c B C H n` bounds the optimal up rate $\mu(t)$ at
  a nonnegative rational penalty per even-input up, with the number
  of halvings fixed. For its soundness and completeness see
  `verify_sound`, `verify_complete` in `Bounds.LadderPriceEnclose`.
* `interval r ε a b u v` certifies $a<S(r)<b$ and $b-a<\varepsilon$,
  where $S(r)$ is the typical speed for the full path with premium
  $r\ge0$. This includes the unpriced minimum length at $r=0$.
  See `interval_sound`, `interval_complete` in
  `Bounds.LadderPriceInterval`.
* `budget ρ ε a b u v` certifies $a<F(\rho)\le b$ and
  $b-a<\varepsilon$ for the hard exception budget $\rho\log x$.
  At zero this means the right limit, without any assertion on
  ordinary Collatz convergence. See
  `budget_sound`, `budget_complete` in `Bounds.LadderPriceBudget`.

## The weighted dyadic test

`candidate` enumerates ordinary and relaxed prefixes with a specified
remaining operation allowance. The depth-zero fallback is the number
of remaining halvings, a valid upper bound by ordinary continuation.
Every path attaining the minimum charge through $b$ halvings uses
at most $b$ ups. At depth $2b$ the recursion is therefore exact.
The upper certificate is the mean cost through $n+1$ halvings divided
by $n+1$, calculated on all $2^{n+1}$ residues.

The lower certificate extends the [unweighted test](certificates.md).
Take $c\ge2$, $B\ge3$, $C\ge2c(1+t)$ and $H\ge1$, with $c$ rational
and $B,C,H$ integral. Define
$$
 W=2BC+1,\qquad d=W+C,\qquad J=2d(2B+4).
$$
Let $N$ count the residues modulo $2^{WH}$ that admit some horizon
$j\in[H,WH]$ with weighted up cost at most $j/c$. Test
$$ N(2H^2)2^J\le2^{WH}. $$
If it passes, the lower bound is $(B-2)/(Bc)$. Otherwise the verifier
uses zero.

For soundness start with a cheap trace through $BmH$ halvings. Take
weighted first passages at levels $iH$, recording the two counters
of ups and exceptions. At least half of the consecutive record
intervals have at most $2BH$ ups. Such an interval yields a test
with horizon between $H$ and $WH$. Binning each counter in units of
$H$ gives two monotone sequences. At each selected cut there are at
most $H^2$ possible counter remainders and two possible offsets of
the starting integer. These account for the factor $2H^2$.
From the successful intervals select a family spaced by $d$ levels
in the index $i$. Conditional dyadic counting on disjoint windows
gives at most $2^{-J}$ per cut, with at least $m/(2d)$ cuts. Summing
over encodings of both counters and the selected cuts costs at most
$2^{(2B+3)m}$. The cheap trace event thus has probability at most
$2^{-m}$. If $\mu(t)$ were strictly below the certified lower bound,
the upper-tail theorem would contradict this estimate as $m$ grows.

Conversely if $1/c<\mu(t)$, the exponential lower-tail theorem gives
a bound on $N/2^{WH}$ decaying exponentially in $H$ for fixed $B,C$.
This absorbs both the growing remainder count and the constant code
loss. Choosing $c$ and $B$ first allows the certificate to exceed
any strict nonnegative lower bound for $\mu(t)$.

## From halving counts to speed intervals

Comparing the priced speed to a candidate $a>0$ amounts to comparing
$$
 \mu\left(\frac r{1+a\log 3}\right)(1+a\log 3)
 \quad\text{with}\quad a\log2-1 .
$$
For a lower certificate use an upper approximation to $\log 3$
inside $\mu$ and a lower approximation outside it. Apply the lower
certificate for the resulting rational effective price, and use an
upper approximation to $\log 2$ on the right. Reverse the directions
for an upper certificate, using the finite mean. The logarithm
approximations use the series for $\log((1+x)/(1-x))$ with rational
$x$ and exact rational remainder bounds. The check is complete by
continuity of $\mu$ and strict separation at every candidate except
the exact boundary.

For hard budgets, use $F(\rho)=\sup_{r\ge0}(S(r)-r\rho)$. Any lower
bound can be witnessed at one rational price by rounding a witnessing
real price upwards by sufficiently little. For the upper bound use
a grid of prices of spacing $1/M$ with $K\rho\ge11M$. Beyond the grid
the penalty exceeds the ordinary benchmark. At grid cell $i$, use
the upper certificate at price $(i+1)/M$ and subtract the penalty
$i\rho/M$. The possible excess is at most $\rho/M$ by monotonicity.
All $K$ upper certificates are supplied as a finite array.
At $\rho=0$ the extra option of bounding $3/\log(4/3)$ directly
supplies arbitrarily precise upper certificates.

## Trust

The printed soundness theorems use only the standard three axioms
`propext`, `Classical.choice`, `Quot.sound`.
Completeness additionally uses `Lean.ofReduceBool`, `Lean.trustCompiler`
through the verified restart cover in the lower-tail theorem. This
trust is used to prove existence of narrow certificates. Checking a
given certificate for soundness does not depend on that cover.
