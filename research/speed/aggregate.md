# Aggregation by recursive price reductions

This is the argument formalized in [Bounds.AggregateRate](../../Bounds/AggregateRate.lean)
and its dependencies. It adapts the many-cuts argument of
[aggregation.md](../recurrence/aggregation.md) directly to weighted
moments, removing the recursion in the hard exception budget.

For a uniform integer $x$ with $b$ bits, allow a start
$3^a(x+w)+Z$ with $0\le w<1$ fixed, $a\ge0$ integral, $0\le Z\le200$
and the starting state integral. Minimize $a+u+t e$ over all such
starts and all paths with $u$ ups, $b$ downs and $e$ exceptions. Call
this minimum $C_t$. At nonnegative price $t$ it suffices to consider
$a+u\le b$ by the ordinary path with $a=0$. Write
$$
 M_b(t,\lambda)=\sup_w \mathbb E\exp\{\lambda(b/2-C_t)\}.
$$
The theorem `Aggregate.uniform` gives absolute $P,K\ge1$ with
$$
 M_b(P/\lambda,\lambda)\le\exp\{K(1+\lambda^2 b)\}
 \quad(\lambda>0).
$$

## Cutting and recentering

[AggregateRecords](../../Bounds/AggregateRecords.lean) and
[AggregateMiddle](../../Bounds/AggregateMiddle.lean) count cuts when
$b\ge1000$ and $u\le b/2$. Starting at each previous mark, take the
first prefix whose slope is at most $1/2$. Its slope is strictly
above $1/4$. Since $3^3<2^5$, at least $\lfloor b/12\rfloor$ marks
are available. The state error from the starting linear baseline
$3^a(x+w)$ obeys $Z'\le Z/2+i$ at each mark, where $i$ counts the
intervening ups. Thus the sum of marked errors is at most $200+2u$.
At least $b/100$ distinct cuts remain with $Z'\le200$ and down count
$j\in[b/100,99b/100]$.

Fix such a $j$ and suppose the prefix spent $f$ exceptions. Write
$x=i+2^j z$, $0\le i<2^j$. Given only $i$ and $f$, let $m$ be the
minimum previous up count, including the initial exponent, among
prefixes with at most $f$ exceptions. Trailing ups can be removed,
so admissibility of this minimum is controlled by the low bits.
Put $\theta=3^m(i+w)/2^j$. If the actual previous up count was $p$,
the suffix starts at
$$
  3^{p-m}\bigl(\lfloor\theta\rfloor+3^m z+\{\theta\}\bigr)+Z'.
$$
The fresh integer part is uniform modulo $2^{b-j}$, because $3^m$ is
odd. This accounts for all possible previous up counts without a
union bound on $p$. See [AggregateShift](../../Bounds/AggregateShift.lean).

## Recursive inequality

Suppose for each middle split both child prices $t_i$ are nonnegative
and $\lambda(t-t_i)\ge2\delta>0$. On the part where an optimal path
spends at least one exception and $C_t\le b/2$, its exponential weight
is at most the product of the two child weights times
$\exp(-\delta(f+1))$. The first child charges at most $m+t_j f$,
the second includes the initial charge $p-m$. After averaging, sum
over $f$ at cost at most $1/\delta$ by the geometric series.
Sum over $j$ and divide by the guaranteed number of cuts. The
nonpositive saving part costs at most $1$. The zero-exception part
uses the [ordinary-family estimate](coupling.md) with constant $C\ge1$.
Thus
$$
 M_b(t,\lambda)\le1+\exp(C(1+\lambda^2 b))
 +\frac{100}{\delta}\max_j M_j(t_j,\lambda)M_{b-j}(t_{b-j},\lambda).
$$
See [AggregatePair](../../Bounds/AggregatePair.lean),
[AggregateSum](../../Bounds/AggregateSum.lean) and
[AggregateStep](../../Bounds/AggregateStep.lean).

## Solving the recursion

Write $s=\lambda^2 b$, $B=C+1000$, $L=400\exp(10B)$ and $K=10^5 B$.
Horizons below $1000$ use the trivial bound $\exp(\lambda b/2)$.
First use price $L\sqrt b$. For $s\ge1$ the price gap allows
$\delta=\exp(10B)$, since $\sqrt j\le(199/200)\sqrt b$. Induction in
[AggregateSmall](../../Bounds/AggregateSmall.lean) gives log moment at
most $B(1+s)$ in this range and $B(3+s)$ for all $s$, using
$\exp(\lambda x)\le1+\exp(x/\sqrt b)$ for smaller $\lambda$ and $b>0$.

For $s\ge1/100$ switch to
$$
 t(s)=\frac{L}{\lambda}\left(3-\frac1{100s}\right),
 \qquad H(s)=Ks-\log s-1000 .
$$
Up to $s=1$ the price dominates $L\sqrt b$ and $H$ covers the
previous bound. Above $1$ both child scales $u,v$ are at least
$s/100$ and sum to $s$. The price gap now allows $\delta=1/s$.
The two child envelopes satisfy
$H(u)+H(v)\le H(s)-\log s-200$, paying that factor $s$.
This proves the bound at price $P/\lambda$ with $P=3L$ by monotonicity.
See [AggregateLarge](../../Bounds/AggregateLarge.lean).

Finally take the actual start $a=w=Z=0$, apply the exponential tangent
inequality and send $b$ to infinity, using convergence of normalized
means from [PriceExponential](../../Bounds/PriceExponential.lean).
With $\lambda=P/t$, this gives $1/2-\mu(t)\le2KP/t$ for $t\ge1$.
Both public declarations `Aggregate.uniform` and `Aggregate.gain`
use only the standard Lean axioms listed by `#print axioms`.
