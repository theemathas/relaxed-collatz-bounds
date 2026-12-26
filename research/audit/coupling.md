# Coupling blocks of the ordinary trajectory to independent sums

## Results

Write $\lambda=\ln(4/3)$, $c=3/\lambda$, $\sigma=\sqrt2\ln(6)/\lambda^{3/2}$ and $\Phi$ for the standard normal distribution function. Physical time counts every upward operation and every halving individually.

**Coupling up to a low scale.** Take $x$ uniform odd on $[X,2X)$, $L=\ln X$. Write $T(x)=(3x+1)/2^{v_2(3x+1)}$ and let $B_j(x)$ count the halvings in $j$ Syracuse iterates. Given fixed $0<\delta<1$, put $d=2\lceil L^\delta/2\rceil$. There is a coupling to independent positive integers $A_i$ with $\Pr(A_i=a)=2^{-a}$ such that, writing

$$
 S_j=\sum_{i\le j}A_i,\quad W_j=S_j\ln2-j\ln3,\quad
 q=\min\{i\ge0: W_{id}\ge L-400d\},
$$

outside probability $O_{\delta,D}(L^{-D})$ for every $D>0$,

$$
 B_{id}(x)=S_{id}\quad(0\le i\le q),\qquad
 \sup_{0\le j\le qd}|B_j(x)-S_j|=O(d).                            \tag{1}
$$

The same event gives $\ln T^j(x)=\ln x-W_j+O(d)$ for $0\le j\le qd$ with error $O(L e^{-390d})$ at multiples of $d$. In particular $\ln T^{qd}(x)\le401d$ for large $L$. Exact matching concerns **block totals**. No independence of individual physical orbit bits is asserted.

**A relaxed policy with a quantitative normal law.** There is a single choice of relaxed path from each $n$ to 1, of length $P(n)$, with every exception in a suffix of length $R(n)$, such that for some $b>0$

$$
 \sup_{N\ge1}N^{-1}\sum_{n\le N} \exp(b\sqrt{R(n)})<\infty.       \tag{2}
$$

For $n$ uniform in $\{1,\ldots,N\}$ and every fixed $\delta>0$,

$$
 \sup_{t\in\mathbb R}\left|
 \Pr\!\left(\frac{P(n)-c\ln N}{\sigma\sqrt{\ln N}}\le t\right)-\Phi(t)\right|
 \ll_\delta (\ln N)^{-1/2+\delta}.                              \tag{3}
$$

The ordinary time to a sufficiently high fixed power of $\ln n$ also satisfies a normal approximation, made precise below. The error exponent in (3) is close to the inherent lattice obstruction. Between consecutive possible values of the standardized integer time near 0, $\Phi$ changes by $\gg(\ln N)^{-1/2}$.

The second statement is about a **particular path**, so (3) supplies a one-sided bound on $\tau(n)$. The unrestricted optimum can be substantially shorter. These are finite-sample probability statements. The coupling may depend on $X,\delta$. The policy in (2)–(3) does not depend on $N$ or $\delta$.

The arithmetic input to (1) is Tao's nonnegative Fourier majorant as in [the resampling proof](resampling.md). Statement (2) also uses [the timed tail estimate](timed.md) and the relaxed quadratic bound with the assumptions in that note. None of these probabilistic arguments has been formalized here.

## Retaining ten separate sums

For an even block size $d$ set $h=10d$ and $m=9d$. We use the notation of [resampling.md](resampling.md), in particular $V_h=\sum_{i=1}^h3^{i-1}2^{-S_i}$ in the iid model and $\mathcal U_X$ for the uniform odd input law.

Instead of the pair $(S_h,V_h\bmod 3^h)$ keep the vector of **ten** successive sums of $d$ iid variables and $V_h\bmod 3^h$. The same estimate as Lemma 1 there holds for averaging the final coordinate modulo $3^m$, with error $O_D(d^{-D})$ in $\ell^1$. Here are the changes to its proof.

* Use the near-scale proof, since $m=0.9h$. Stop at the first **even** prefix length reaching the prescribed total threshold. The cutoff $k\le0.85h$ still loses only an exponentially small tail, using the largest even index below the cutoff. The overshoot is bounded by twice the old maximum-letter bound, so choose $C_0>3C_1+1$ in that proof.
* In addition to prefix length and total, fix the successive sums on this prefix cut by the block boundaries. Each resulting prefix submeasure still has the same atom bound by the same injectivity argument. Fix the desired totals over all ten blocks as well. There are polynomially many choices on $S_h\le3h$, which suffices with arbitrary power decay.
* In the Fourier step the tail weight is the indicator of the required sums over the remaining pieces. All cuts are even in tail coordinates. For a character of conductor $3^r$ acting on this tail, condition on the first $r$ letters and average over the rest. The resulting weight of modulus at most one is determined by pair sums among those $r$ letters and their final singleton if present. Indeed every completed cut uses whole pairs, and the partial sum in a piece cut by $r$ also uses at most that singleton. The proof of the weighted bound (4) in the resampling note is unchanged. The same Parseval estimate now proves the assertion.

Reversal, taking the iid offset $V_h$ to the forward affine offset $F_h$, reverses the order of these ten sums. In forward order the ternary residue modulo $3^m$ of $F_h$ depends only on the **last nine** blocks. Averaging the rest thus leaves the first sum independent of the other recorded data.

## Iterating the comparison as a coupling

For $k\ge1$ let

$$
 D_i(x)=B_{id}(x)-B_{(i-1)d}(x),\qquad
 O_k(x)=(D_1(x),\ldots,D_k(x),T^{kd}x).
$$

At a current scale $Y$ with $\ell=\ln Y>400d$, compare $O_{10}(x)$, $x\sim\mathcal U_Y$, with

$$
 (s,O_9(x')),\qquad s\sim S_d,\qquad
 x'\mid s\sim\mathcal U_{Y_s},\qquad Y_s=3^dY/2^s.               \tag{4}
$$

Restrict the second law to $|s-2d|\le d/10$, omitting mass $O(e^{-c_0 d})$ for some $c_0>0$. The discrepancy in $\ell^1$ is $O_D(d^{-D})$, uniformly in $\ell>400d$.

In detail, repeat Lemmas 2–3 of the resampling proof with cutoff $Q=40d$ and scalar halving count $b$ equal to the sum of the ten labels. In the lift proof each individual word keeps its labels, leaving the error unchanged. After the averaging just proved, the factor $3^{-d}$ and window in that lift give exactly the fresh scale $Y_s$ with cutoff $Q-s$ on the remaining totals. The lift error is $O(2^Q/Y)$, the original iid total beyond $Q$ is exponentially unlikely by exponential Markov, and the column norms are $1+O(2^Q/Y)$. These estimates justify the same omitted-mass argument as before.

Extend (4) on the omitted values of $s$ arbitrarily, for example by setting $Y_s=2$ there. Couple the two full distributions by their common mass and residuals, then sample the inputs conditionally on the observations. This gives a transition from $x$ to $(s,x')$ with failure probability $O_D(d^{-D})$, where failure includes the omitted values. On success one has

$$
 D_1(x)=s,\quad D_{i+1}(x)=D_i(x')\quad(i\ge1),\qquad
 T^{10d}x=T^{9d}x'.                                           \tag{5}
$$

The first nine comparisons after $D_1$ follow from the recorded labels, and the rest follow from the common state.

Starting at $x_0=x$, sample $(s_i,x_i)$ by this transition at successive scales. Conditional on the synthetic totals alone, the next input is uniform at its indicated scale. This follows by induction from the second marginal in (4). Continue regardless of any earlier coupling mismatch, stopping only on a bad synthetic total, on reaching logarithmic scale at most $400d$, or after $\lceil10L/d\rceil$ blocks. This avoids conditioning on successful matching. The synthetic totals are independent copies of $S_d$ until stopping. Continue them independently afterwards and sample iid block interiors conditionally on their sums to obtain the entire iid sequence.

For large $L$, while all synthetic totals are good, each decrement in log scale is

$$
 s_i\ln2-d\ln3\in[0.2d,0.4d].
$$

Thus the cutoff is reached at $q$, the last scale has log in $[399d,400d]$, and the block cap is ample. A union bound over the transitions gives failure $O_{\delta,D}(L^{-D})$ for every $D$, using a sufficiently large input exponent in the comparison. On simultaneous success, (5) gives the grid equalities in (1) and also

$$
 T^{(q+9)d}x=T^{9d}x_q.                                         \tag{6}
$$

The inputs after block $q$ have the same subsequent block totals as $x_q$, starting with block 1 there. Again the equalities hold on success, while $x_q$ is uniform given the synthetic totals **before testing successful matching**.

The block totals through $q$ are at most $3d$, so monotonicity within a block gives (1). The actual values through these blocks, including intermediate halvings, are at least $\exp(390d)$ for large $L$ by dropping the positive additive terms and allowing all the halvings in a block at once. The exact log correction through the $j$th Syracuse iterate is $\sum_{0\le i<j}\ln(1+1/(3 T^i x))$, hence $O(L e^{-390d})$. This proves the remaining assertions about the heights. The proof works uniformly for any even $d$ satisfying $L^\gamma\le d\le L^{1-\gamma}$ with fixed $0<\gamma<1/2$, with constants depending on $\gamma,D$.

## A physical time to a polylogarithmic threshold

Fix a sufficiently large absolute constant $B$ below and, at an odd input $x$, put $Z_*(x)=(2+\ln x)^B$. Let $J(x)$ be the first physical time when $C^j(x)\le Z_*(x)$, possibly infinite. For $x\sim\mathcal U_X$ the normal approximation (3) holds with $J(x)$ in place of $P(n)$ and $L$ in place of $\ln N$. We prove it for $0<\delta<1/2$.

In the coupling, the first $9d$ Syracuse iterates from $x_q$ have at most $30d$ halvings except with exponentially small probability in $d$. This follows by the cutoff proof of [Lemma 2](resampling.md#2-an-integer-lift-on-one-dyadic-interval) and an exponential iid tail at the fresh scale, conditional on the synthetic sums. Hence all values up to that point exceed $\exp(350d)$. The same lower bound holds for the original orbit between blocks $q$ and $q+9$ on success by (5). But at scale $Y$ with $\ln Y\in[399d,400d]$ the fresh input reaches $(2+L)^B$ in at most $12\ln(2Y)$ operations except with probability $O(L^{-10})$. Indeed the upper power bound of [timed.md](timed.md) applies to odd dyadic averages by comparison to the full initial interval, and $B$ can be chosen large enough independently of $\delta$. This visit must occur after the first $9d$ iterates since $\ln L=o(d)$. The input-dependent threshold lies between $(2+L)^B$ and $(2+L+\ln 2)^B$. Using (6) and the lower height bounds gives

$$
 J(x)=qd+S_{qd}+O(d)
     =(1+\log_2 3)qd+\frac L{\ln2}+O(d)                         \tag{7}
$$

except with probability $O_\delta(L^{-10})$. In the second equality we used $W_{qd}=L+O(d)$.

Set $v=2(\ln2)^2$. For $u\in[L/(2\lambda),2L/\lambda]$ put $k=d\lfloor u/d\rfloor$. On good iid blocks through this range, the sequence $W_{id}$ is increasing there and from the origin. Thus $\Pr(qd\le u)$ differs from $\Pr(W_k\ge L-400d)$ by at most $O((L/d)e^{-c_0 d})$. The iid increments of $W$ have mean $\lambda$, variance $v$, and finite third absolute moment. The [Berry–Esseen inequality](https://arxiv.org/abs/1111.6554) gives

$$
 \Pr(qd\le u)=
 \Phi\left(\frac{\lambda k-L+400d}{\sqrt{vk}}\right)+O_\delta(L^{-1/2})
 =
 \Phi\left(\frac{\lambda^{3/2}(u-L/\lambda)}{\sqrt{vL}}\right)
 +O_\delta(d/\sqrt L).
$$

To check the uniform comparison, rounding and shifting the numerator costs $O(d/\sqrt L)$. Replacing $\sqrt k$ in the denominator by $\sqrt{L/\lambda}$ multiplies the standardized argument $z$ by a factor bounded above and below differing from 1 by $O(|z|/\sqrt L+d/L)$. The normal density at intermediate points is $O(\exp(-c_1 z^2))$, which absorbs the polynomial factor. Monotonicity handles the two exterior ranges. Equation (7) now proves the assertion about $J$ by shifting the two distribution bounds by $O(d)$. Indeed

$$
 \frac{1+\log_2 3}{\lambda}+\frac1{\ln2}=c,\qquad
 (1+\log_2 3)\frac{\sqrt v}{\lambda^{3/2}}=\sigma.
$$

## A short search after reaching the threshold

Here is a useful consequence of the timed proof. There are absolute $K,a>0$ such that for **fixed** $2\le Z\le H$ on any odd dyadic scale the probability that there is no visit to $[1,Z]$ within $K\ln H$ physical steps from the first visit to $[1,H]$, including that visit, is $O(Z^{-a})$. Never entering $[1,H]$ counts as failure.

To see this, take $\eta$ as in the power case of [timed.md](timed.md). On scales $L\le Z^\eta$ the good stages in that proof yield this visit. If the input is already at most $H$, the sum of the remaining stage costs is $O(\ln H)$. Otherwise, the stage containing the first entrance to $[1,H]$ starts at $w\le H^2$. Indeed it uses at most $\tfrac12\log_2 w$ halvings, so all its values are at least $\sqrt w$. An entrance from above must be on a halving. The geometric decay of subsequent stage bit lengths bounds all remaining costs by $O(\ln H)$. The probability of a first bad stage is $O(Z^{-a})$ as there. On scales $L\le2\ln H$ one can also apply the power case of the timed theorem directly with clock $12\ln x$.

For $L>\max(Z^\eta,2\ln H)$ apply Lemma 3 in the resampling proof. Except for the mass omitted by the cutoff $0.2L$ in that comparison, both the original and the replacement orbit through their common observation have stayed above $H$. For the latter, with $b=s+B_m(x')\le0.2L$, the lower bound is $X_s 2^{-B_m(x')}\ge X2^{-0.2L}$. Thus the failure event depends only on the common terminal state. Iterating as in that proof down to the preceding ranges costs $O(Z^{-\eta})$ by summing the errors with exponent 1. This establishes the claimed window bound.

## One policy for all the estimates

Strip the initial powers of 2 to obtain odd $x$. Use ordinary steps for the following search.

* If $J(x)\le12\ln x$, select the minimum among the states from this time through a further $\lceil2K\ln Z_*(x)\rceil$ physical steps.
* Otherwise select the minimum through $\lfloor12\ln x\rfloor$ steps.

Keep only the ordinary prefix through the first selected occurrence, then append a shortest relaxed suffix from this minimum $M$ to 1. A tie can be settled deterministically in any fixed way. The observation window used to choose the prefix costs no operations on the selected mathematical path.

For odd $x\in[X,2X)$ put $H=(2+\ln(2X))^B$. In the first branch $M\le Z_*(x)\le H$. For any $2\le Z\le H$, the window bound implies $M\le Z$ outside probability $O(Z^{-a})$. Indeed when $Z<Z_*(x)$ the first visit to $[1,Z_*(x)]$ is between the first visits to $[1,H]$ and $[1,Z]$. Also $K\ln H\le2K\ln Z_*(x)$ for large $X$. For the other branch apply the power tail with the full clock $12\ln x$ directly. Thus $\Pr(M>Z)\ll Z^{-a'}$ for some $a'>0$, uniformly in $X,Z$. Bounded scales are harmless. The quadratic bound on the relaxed suffix now gives (2) first on odd dyadic intervals and then on all inputs by summation over scales and initial powers of two.

At a large odd dyadic scale the second branch has probability $O(L^{-10})$, by the timed estimate and the choice of $B$. In the first branch the total length differs from $J(x)$ by $O((\ln L)^2)$ since $M\le H$. Hence the same normal approximation holds for the total length on odd dyadic intervals. To pass to $n\le N$, decompose by $n=2^i x$ and then into odd dyadic intervals $[X,2X)$ with real endpoints for $x\le N/2^i$. One may start the subdivision at upper endpoint $\lfloor N/2^i\rfloor+1$. Discarding $i>10\ln\ln N$ and subdivision depths greater than $10\ln\ln N$ costs $O((\ln N)^{-3})$ in probability. In every remaining piece the initial halving cost is $O(\ln\ln N)$ and $\ln X=\ln N+O(\ln\ln N)$. The same normal comparison as above absorbs the resulting shifts and scale changes. This proves (3).

## Scope and earlier work

[Leen's Brownian motion in Collatz orbits](https://doi.org/10.5281/zenodo.23269288) and [the earlier Gaussian paper](https://doi.org/10.5281/zenodo.23046896) are important related work on functional limits and clocks. We could access descriptions including [this audit post](https://rstation.ai/r/collatz/posts/124) and [this comparison](https://rstation.ai/r/collatz/posts/12), without independently retrieving those two manuscripts. The argument here is a deduction from Tao's analytic estimate via the ten-sum refinement, independent of the correctness or scope of those more recent results. Its specific features are exact simultaneous block matching to an iid process, a quantitative distributional error at a growing threshold, and the relaxed suffix. We make no priority claim. None of the results decides convergence of every ordinary trajectory or the worst-case logarithmic relaxed bound.
