# Counting extensions that follow a prescribed curve

The [profile theorem](profiles.md) asks which paths of successive
optima are possible. This note asks how many inputs achieve a
specified trajectory of those optima. Units here are **ups**, so the
profile in this note would be multiplied by $\ln3$ in that theorem.
All logarithms are natural.

## Quantifiers in the Lean theorems

Let $A_k(x)$ denote the least up count to achieve exactly $k$ halvings.
Let $\mu$ be the limiting mean up count per halving and let
$R(p)=\inf_{\theta\ge0}(P(\theta)+p\theta)$ be the [logarithmic lower-tail
rate](prefix-mean.md). Fix arbitrary $i,d$ with $0\le d<2^i$.
For $X$ uniform on $[0,2^n)$, write
$$
  Z_k=A_{i+k}(d+2^i X)-A_i(d)\qquad (0\le k\le n).
$$
The costs at different horizons are minimized separately. Thus we are
counting inputs, with no requirement that a single legal word realizes
all these minima. The representative zero in a dyadic interval can
always be replaced by a positive representative.

**Curved case.** For each $\epsilon>0$ there is an absolute finite
width $W=W(\epsilon)>0$ such that for **every** sequence
$0\le p_j\le\mu$, all prefixes and all $n$,
$$
 \Pr\left(\forall k\le n,\quad
  |Z_k-\sum_{j<k}p_j|\le W\right)
 \ge \exp\left(\sum_{j<n} R(p_j)-n\epsilon\right).
$$
See [Tube.curved](../../Bounds/TubeLaw.lean).
This is a lower bound only. The increments may change at every step.
When the right side is smaller than $2^{-n}$, it still implies that
at least one continuation exists. It need not imply exponentially
many distinct choices of high bits.

**Straight lines.** For every $\epsilon>0$ there is a single
$W>0$ such that for all $0\le p\le\mu$, all prefixes and all $n$,
$$
 \Pr(\forall k\le n,\ |Z_k-pk|\le W)\ge e^{n(R(p)-\epsilon)} .
$$
For each such $p$ and each fixed width $V$ (including $W$) there is
a threshold after which, uniformly in the prefix,
$$
 \Pr(\forall k\le n,\ |Z_k-pk|\le V)\le e^{n(R(p)+\epsilon)} .
$$
See [Tube.straight](../../Bounds/TubeLaw.lean). Thus allowing a large
fixed width gets arbitrarily close to the endpoint rate. At $p=\mu$
this gives at least $2^n e^{-n\epsilon}$ words. It does not give a
positive limiting probability at fixed width. At $p=0$ the lower
bound permits as few as one word.

## Proof

For the upper bound use the terminal budget $pn+V$, the conditional
CDF bound and a fixed nearly optimal tilt for $p$. The additive change
$V$ costs at most a constant in the tilt estimate, including at $p=0$.
See [tube_upper](../../Bounds/LadderTubeUpper.lean).

For the lower bound let $r$ denote the desired slope averaged over
one block. It belongs to $[0,\mu]$.

1. For any $\delta>0$, at every sufficiently large block size $b$,
   the probability of $(r-\delta)b<Z_b\le rb$ is at least
   $\exp(b(R(r)-\epsilon/2))$, uniformly in $r$ and all low words.
   The [interval estimate](../../Bounds/BasinTubeBand.lean) uses the
   logarithmic error in the CDF and strict monotonicity up to $\mu$.
   For [uniformity](../../Bounds/BasinTubeUniform.lean) use concavity
   of $R$, $R(\mu)=0$, and $R(\mu-\delta)<0$ when $\delta\le\mu$.
   These give a uniform positive gap between $R(r-\delta)$ and $R(r)$
   for $r\in[\delta,\mu]$. For $r<\delta$ the lower endpoint is
   automatically excluded.
2. Choose a positive integer $Q$ with $Q\epsilon/2>\ln2$ and use
   $\delta=1/(20Q)$, $b=Qh$ for sufficiently large $h$.
   Take $m=b+h$. Enter each block with discrepancy $e\in[-1,0]$.
   After any success in step 1 require exactly
   $t=\lfloor rm-e-Z_b\rfloor$ further ups in the **difference of
   optima** over $h$ bits. We have
   $0\le t\le h/2+h/20+1\le3h/5$ since $\mu\le1/2$ and $h\ge20$.
   [BasinMean.corrective](../../Bounds/BasinTubeCorrect.lean) realizes
   every such integer by at least one $h$-bit choice after any prefix.
   Use a maximal extension until reaching $t$ and then a flat extension.
   An additional halving changes the optimum by zero or one. See
   [the profile construction](profiles.md).
3. The new discrepancy belongs to $[-1,0]$. Paying for all $h$
   correction bits gives a block probability at least
   $2^{-h}\exp(b(R(r)-\epsilon/2))\ge \exp(m(R(r)-\epsilon))$.
   See [TubeBlock](../../Bounds/TubeBlock.lean).
   The width $m+1$ suffices at *every* intermediate horizon, including
   the final incomplete block, since both costs and targets can
   increase by at most one per bit.
4. Concatenate using conditional counting on each low word. No
   independence of the decisions or of the optima is required.
   For a varying profile [concavity](../../Bounds/LadderTubeJensen.lean)
   gives $m R(r)\ge\sum R(p_j)$ within the block.
   The incomplete last block has no restriction and its share of
   the lower bound is at most one. See [TubeChain](../../Bounds/TubeChain.lean)
   and [TubeCurve](../../Bounds/TubeCurve.lean).

The concatenation and concavity lemmas have only the three standard
axioms. The final results also use the project's native checks.
