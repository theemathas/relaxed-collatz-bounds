# Rates for the minimum under an ordinary time limit

Use ordinary Collatz $C$, natural logs and $c=3/\log(4/3)$ as in [the resampling proof](resampling.md). Fix $\epsilon>0$ and set

$$
 M_f(n)=\min_{0\le j\le c\log n+\epsilon\sqrt{\log n}\,f(\log n)} C^j(n),
 \qquad
 D_f(Z)=\sup_{N\ge1}\frac{\#\{n\le N:M_f(n)>Z\}}{N}.
$$

**Theorem.** For $Z$ large, with constants depending on $\epsilon$ and $f$, we have the following orders of magnitude.

| Time tolerance function $f(L)$ | $-\log D_f(Z)$ |
| --- | --- |
| $\log(2+L)$ | $\asymp (\log\log Z)^2$ |
| $L^\theta$, fixed $0<\theta<1/2$ | $\asymp (\log Z)^{4\theta/(1+2\theta)}$ |
| $\sqrt L$, $0<\epsilon\le10^{-4}$ | $\asymp\log Z$ |

For $f(L)=\sqrt L$ the upper bound $D_f(Z)\ll Z^{-c_\epsilon}$ holds for **every** $\epsilon>0$ by monotonicity. The supremum in this statement matters. The lower examples can have different size $N$ for each $Z$. They do not give a positive density of orbits whose unrestricted minimum exceeds $Z$.

In particular, follow ordinary Collatz to $M_f(n)$ and then use a shortest relaxed suffix of length $R(n)$. Under the same quadratic theorem as in [resampling.md](resampling.md), with $f(L)=\sqrt L$ and any fixed $\epsilon>0$, this path costs at most

$$
 (c+\epsilon)\log n+R(n),\qquad
 \sup_{N\ge1}\frac1N\sum_{n\le N}\exp(c'_\epsilon\sqrt{R(n)})<\infty       \tag{1}
$$

for some $c'_\epsilon>0$. Indeed $R(n)\ll(1+\log M_f(n))^2$ and the bound on $D_f$ gives an exponential tail for $\log M_f(n)$. All applications of $U$ at even inputs lie in this suffix. For an additional saving, [the common-divisor bound](../recurrence/moment.md) allows $\sqrt{R}$ in (1) to be replaced by $\sqrt{R\ln(2+R)/\ln\ln(3+R)}$ after adjusting the constant. This function is eventually increasing and at the stated upper bound for $R$ it is $O(1+\ln M_f(n))$. The lower estimates for $D_f$ concern ordinary motion only.

## A concentration estimate with a fixed lower barrier

Write $z=\log Z$, and let $T=T(z)$ be respectively $(\log z)^2$, $z^{4\theta/(1+2\theta)}$, or $z$ in the three cases. As $z\to\infty$, $\log z=o(T)$ and $T\le z$. Uniformly in $L\ge z/2$,

$$
 \sqrt{LT}\ll z+\sqrt L f(L).                                      \tag{2}
$$

For the power functions split at $L=z^{1/(1/2+\theta)}$, including $\theta=1/2$. The first case follows directly from $L\ge z/2$.

We give details of the counting input, adapting [the drift argument](density.md) to both sides of the ordinary passage time. Take integers $y$ in $[Y,4Y)$, $\ell=\log Y\ge z/2$. We may restrict to one progression of odd difference $P\le Y^{0.02}$. Suppose

$$
 z\gg1,\qquad \ell\le \exp(\eta T)
$$

for a small enough $\eta$ chosen below. At $y$ let the ordinary time to first visit $[1,Z]$ be $J(y)$, with value $+\infty$ on failure. For any sufficiently small fixed $\gamma>0$, outside

$$
 O\left((Y/P)\ell^6 e^{-c_0\gamma^2 T}\right)                    \tag{3}
$$

starts on this progression, the following hold when $y>Z$.

$$
 c(\log y-z)-C_0\gamma\sqrt{\ell T}
 \ \le J(y)\le\
 c(\ell-z/2)+C_0\gamma\sqrt{\ell T}+O(1).                         \tag{4}
$$

Here $c_0,C_0>0$ are absolute and we allow sufficiently large $z$ depending on $\gamma$.

Group ordinary operations into units ending in one halving, with one $U$ if and only if the input was odd. At a stage start $w>Z$ take $s=\lfloor\log_2 w\rfloor$, $h=\lfloor s/2\rfloor$. A good stage has the number $a_j$ of upward steps through each $j\le h$ halvings satisfy

$$
 |a_j-j/2|\le\gamma\sqrt{sT}.
$$

The proportion of bad residues modulo $2^h$ is $O(s e^{-c_0\gamma^2 T})$. The parity word is uniform by induction, since given either initial bit the next value is uniform at one less bit of precision. The standard exponential Markov bound for sums of independent fair bits followed by a union bound gives the estimate.

At a good stage the log ratio $r_j=j\log2-a_j\log3$ differs from $Dj$ by at most $(\log3)\gamma\sqrt{sT}$, with $D=\log2-\tfrac12\log3$. End the stage the first time $r_j\ge Dh/2$, unless $[1,Z]$ is reached first. This happens by $h$ since $T\le z$ and $\gamma$ is small. Each stage duration, including a truncated one, is

$$
 a_j+j=c r_j+O(\gamma\sqrt{sT}).
$$

A completed threshold stage ends at a record ratio. With cumulative ratio $R=2^b/3^a$ the current value has the form $y/R+O(b)$ at a record, as each upward step adds its preceding ratio divided by 3 to the normalized offset. The same argument locally gives $w_{\rm next}\le w\exp(-Dh/2)+O(s)$, so active bit lengths decrease geometrically. In particular $\sum s=O(\ell)$ and the total timing error is $O(\gamma\sqrt{\ell T})$. This applies through every good stage before a first failure.

At a final first hit the cumulative ratio is at least $y/Z$, which proves the lower inequality. For the upper inequality at a final hit, the last stage starts at a record $w>Z$ with $R\le 2y/w$, since $\ell=o(Z)$ and the additive error is $O(\ell)$. During this stage the gain is at most $2^h\le\sqrt w$. Thus the final ratio is at most $2y/\sqrt Z$, proving the upper estimate. The process must stop after finitely many completed threshold stages.

To justify (3), separate the first stage. Only $O(1)$ dyadic bands intersect $[Y,4Y)$ and the progression cycles through all residues modulo $2^h$ once per period. There are $O((Y/P) \ell e^{-c_0\gamma^2 T})$ first-stage failures because $2^h\ll \sqrt Y$ and $P\le Y^{0.02}$. At each later active stage start the cumulative ratio is at least $P$ since already the first threshold gives $\log R\ge D h/2\ge0.04\ell$ for large $\ell$. For fixed cumulative counts $a,b=O(\ell)$ and fixed bad $w$, there are $O(\ell R/P)$ possible $y$ on the progression by $w=y/R+O(\ell)$. Also $R\le2y/w\le8Y/w$. Each band contains $O(2^s s e^{-c_0\gamma^2 T})$ bad $w$, by complete periods. Sum over bands and counts to obtain (3). This argument is uniform in the progression's residue.

## Upper tails on all scales

Use (4) on $[X,2X)$ with $P=1,\ell=L=\log X$. When $2X\le Z$ there is nothing to prove. Choose $\gamma$ sufficiently small depending on $\epsilon$ that, by (2), the upper bound in (4) is at most

$$
 c L-c z/4+\tfrac12\epsilon\sqrt L f(L)
$$

for large $z$. Choose a fixed positive $\eta<1/2$ so small that the factor $\ell^6$ in (3) is absorbed with half the decay exponent whenever $L\le\exp(\eta T)$. This proves the required $O(\exp(-c_1 T))$ failure fraction at those scales.

For larger scales apply [Lemma 3 and the overlap argument](resampling.md#4-keeping-the-physical-clock-and-iterating) on odd starts with budget $H_f(L)=cL+\epsilon\sqrt L f(L)$. We recall the required adjustments. With $d=m=\lfloor0.015 L\rfloor$, $h=2d$, restrict to $|s-2d|\le c_2\sqrt d\log d$ for a sufficiently small fixed $c_2>0$ depending on $\epsilon$. This changes the comparison by $O_A(L^{-A})$ for every $A$. The next scale $X_s=3^d X/2^s$ has $L_s=\log X_s$ between $0.9L$ and $0.999L$. Thus

$$
 H_f(L)-H_f(L_s)\ge d+s,
$$

since $(d+s)-c(L-L_s)=O(c_2\sqrt L\log L)$ and the tolerance difference absorbs this. Let the bad event exclude only visits by odd Syracuse states with index at least $h(X)$ through that budget. Its probability satisfies the recursion (8) of the resampling proof, with this new budget and band.

At the first scale with $L\le\exp(\eta T)$ reached from above we still have $L\ge0.9\exp(\eta T)$. Except with probability $O_A(L^{-A})$, there are at most $0.2L$ halvings in the first $h(X)$ Syracuse iterates by the cutoff estimate in the proof of Lemma 3. Hence every value through these iterates is at least $X2^{-0.2L}>Z$. The visit ensured by (4) occurs later. If necessary append halvings to reach an odd integer at most $Z$, at cost at most $\log_2 Z$, absorbed by the spare $\tfrac12\epsilon\sqrt L f(L)$ on these terminal scales. Thus the bad event here has probability $O(e^{-c_3T})$. Summing the earlier errors, for instance with $A=1$, costs $O(e^{-\eta T})$ by geometric decay of the active logarithms. This proves the bound uniformly on odd dyadic intervals. Dyadic summation and stripping initial factors of two as in the resampling proof give $D_f(Z)\ll\exp(-c_4T)$.

## Lower tails at a suitable scale

Choose real $L$ and $X=e^L$ as follows, in table order.

$$
 L=z^2/(\log z)^2,\qquad L=z^{1/(1/2+\theta)},\qquad L=10^4 z.
$$

In every case $z^2/L\asymp T$, $\ln L=o(T)$ and $\sqrt L f(L)=O(z)$. Let $b=\lfloor0.01L\rfloor$ and prescribe

$$
 a=\lceil b/2+A z\rceil
$$

odd steps among the first $b$ halvings, where $A>0$ is fixed sufficiently large in the first two cases. In the last case take $A=2$. In all cases $a\le0.55 b$ for large $z$. In $[X,2X)$ a fraction at least $\exp(-C T)$ of integers satisfies this prescription. Indeed the parity count gives $\binom ba$ classes modulo $2^b$, with many periods in the interval. The central binomial estimate at proportion $a/b$ costs $\exp(-O((a-b/2)^2/b+\log b))$ compared with $2^b$, by Stirling's formula and the second derivative of binary entropy on $[1/2,0.55]$.

Fix any one such parity word. No early visit to $[1,Z]$ is possible since $X2^{-b}>Z$. With $R=2^b/3^a$ the endpoint $y$ belongs to $[Y,4Y)$, $Y=X/R$, since the offset is at most $b2^b$. As the original inputs run through that residue class, these endpoints form a progression of difference $P=3^a$ with $\asymp Y/P$ members. Here $P\le Y^{0.02}$ and $\ell=\ln Y\asymp L$. The lower estimate in (4) holds for all but an $o(1)$ fraction of this progression, uniformly in the word.

The first part costs exactly $c\log R+(1+c\log3)(a-b/2)$. Hence the full hitting time for this fraction is at least

$$
 c L+\big((1+c\log3)A-c\big)z-C_0\gamma\sqrt{\ell T}.
$$

In the first two cases take $A$ sufficiently large in terms of $\epsilon$. In the last case the positive coefficient $(1+c\log3)2-c$ exceeds 10, whereas $\epsilon L\le z$. In each case take $\gamma$ small enough that the bound exceeds $H_f(\log n)$ throughout $[X,2X)$, using $\sqrt{LT}=O(z)$ and $\log n=L+O(1)$. This gives the desired lower bound for $D_f$ by taking $N=\lceil2X\rceil$.

## Context

The infinite-horizon power tail predates this argument. See [Nashida's preprint](https://doi.org/10.5281/zenodo.22986671), as described and developed further in [rStation 55](https://rstation.ai/problems/collatz/papers/55). The proof above also splits the count between a direct estimate and a comparison valid at larger scales. It uses the exact dyadic lift and joint mixing from [resampling.md](resampling.md). The two-sided fixed-scale argument shares its prefix-count and progression mechanism with [rStation 191, especially §5](https://rstation.ai/problems/collatz/papers/191), which treats passage to a fixed power fraction in arbitrary translated intervals. The regime here lets that fraction vary with the scale and optimizes a finite physical clock over all sample sizes. The cited rStation papers are related research, with no dependence on their proofs or numerical tunings. The theorem uses Tao's nonnegative Fourier majorant as detailed in the resampling note. We have not verified priority.
