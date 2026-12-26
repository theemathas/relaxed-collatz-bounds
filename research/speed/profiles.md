# Steering the entire minimum-up profile

These statements are Lean theorems. Let $A_b(x)$ be the least number
of ups for exactly $b$ halvings, with arbitrary endpoint. We measure
cost here in units of **logarithmic expansion**, multiplying the up
count by $\ln 3$. This section does not identify that count with total
time to 1.

## Classification up to bounded additive error

Fix an arbitrary $i$-bit word $x$ ($0\le x<2^i$). A continuation is a
sequence $w_k$ of representatives in $[0,2^{i+k})$ with $w_0=x$
and $w_{k+1}\equiv w_k\bmod 2^{i+k}$. Put
$$
  g(k)=(A_{i+k}(w_k)-A_i(x))\ln 3 .
$$
Call $f$ a profile if $f(0)=0$ and
$0\le f(k+1)-f(k)\le\ln 2$ for all $k\ge0$.

* [Steer.infinite](../../Bounds/HorizonWord.lean). There is an
  absolute $C$ such that **every** profile admits a continuation with
  $|g(k)-f(k)|\le C$ at **every** $k$.
  [Steer.track](../../Bounds/HorizonTrack.lean) is the finite statement
  for a single representative at any prescribed horizon.
* [Steer.envelope](../../Bounds/HorizonShape.lean). Conversely, for
  every continuation there exists a profile $f$ with
  $f(k)\le g(k)\le f(k)+C'$ at every $k$, for an absolute $C'$.

For instance, arbitrarily many alternating intervals of zero and
maximal slope are possible with the same uniform tolerance. The
choice of an optimum can change at every horizon. These are the actual
optima among all legal words at that horizon.

## Two choices of continuation

Start a new segment after any low word of length $i$. Put $A=A_i(x)$
and take an optimum ending at $u$. Replacing $x$ by $x+2^i j$
moves this endpoint to $U=u+3^A j$.
The multiplier $3^A$ is odd. Thus we can force any desired residue of
$U$ modulo $2^n$ by choosing $0\le j<2^n$.

1. Take $U\equiv0$ to get $n$ more halvings at no up cost.
   Monotonicity gives zero cost throughout.
2. Let $K$ be the absolute constant in [Rejoin.cap](../../Bounds/RejoinGate.lean).
   Choose $T=U+K+1\equiv0\bmod 2^n$. Every competitor with $i$
   halvings and $A+r$ ups ends at $y$ with
   $$
      0<3^rT-y\le 3^r(2K+1).
   $$
   Indeed with $V=3^A(x+2^ij)/2^i$, positivity and the cap give
   $V\le U\le V+K$ and $3^r V\le y\le 3^r(V+K)$.
   Follow the suffix against a reference starting at $3^r T$,
   multiplying the reference by 3 at each up and halving it at each
   down. It stays integral through $n$ downs. A positive integral gap
   $b$ goes to $3b-1$ at each up, or to $b/2$ at each down.
   It remains a positive integer. After another $k\le n$ halvings
   and $a$ ups, this forces
   $2^k\le 3^{a+r}(2K+1)$.
   Cutting a fresh optimum this way gives $g(k)\ge k\ln2-\ln(2K+1)$
   simultaneously throughout.

See [HorizonSteer](../../Bounds/HorizonSteer.lean). When actual cost is
at or below target, take the second continuation until it reaches or
passes target at positive time. When above, take the first until it
meets or drops below target. Stop at the final horizon if earlier.
At a switch the error has magnitude at most $\ln 3$, since each
extra halving needs at most one more up and both functions are
nondecreasing. During a hard run the error can fall below its
starting level by at most $\ln(2K+1)$, and on a flat run it cannot
increase. Thus $C=\ln3+\ln(2K+1)$ works. Previously fixed bits
continue to give the same optima. A finite branching argument
extracts an infinite word from the finite constructions.

For the converse, [Horizon.bound](../../Bounds/Horizon.lean) gives
$0\le g(n)-g(m)\le(n-m)\ln2+\ln S$ for $m\le n$.
Take $f(n)=\min_{m\le n}[g(m)+(n-m)\ln2]$.

## Consequences for actual times to 1

[Steer.spectrum](../../Bounds/HorizonSpectrum.lean) realizes the
prescribed profile and the following family of [progression laws](horizon.md)
on the same continuation. Fix a natural $J$ and $\varepsilon>0$.
For some $c>0$ and all large $M$, for each $G,k\ge0$ with
$i+k+G\le JM$, all but $2^M e^{-c\sqrt M}$ of the
$2^{M-1}\le y<2^M$ satisfy
$$
 \left|\tau(w_k+2^{i+k}3^G y) -
 [i+A_i(x)+s(M\ln2+(G+A_i(x))\ln3)+ k+(1/\ln3+s) f(k)]\right|
 \le\varepsilon M.
$$
Here $s$ is the unrestricted density speed. The exception bound is
per progression. This follows by inserting the bounded profile
error into the center in the progression law.

**Limitation.** An infinite word need not be eventually zero.
Following the maximal slope to $H$ can require inputs of order
$2^H$. It would take a further argument to force it out to
arbitrarily large multiples of the bit length of a positive integer.
Neither arbitrary profile tracking nor its converse decides the
uniform logarithmic conjecture.
