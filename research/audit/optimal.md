# An ordinary prefix with the optimal Gaussian error order

The exact block matching in [coupling.md](coupling.md) has other uses. For a clock alone there is a simpler scale-dependent argument that removes the small loss in its Gaussian error. It uses the single-sum resampling lemma and concentration of the *independent* process. We are still free to finish with a short relaxed suffix.

Write $\lambda=\ln(4/3)$, $c=3/\lambda$, $\sigma=\sqrt2\ln(6)/\lambda^{3/2}$, with all times in single-operation units. Let $\Phi$ denote the standard normal distribution function.

## A deterministic policy

Start by stripping the initial powers of two. With $x$ the remaining odd integer, use ordinary Collatz $C$ for the least $J\ge0$ minimizing
$$
                   j+(1+\lfloor\log_2 C^j(x)\rfloor)^2.                        \tag{1}
$$
This choice exists and can be made by finite search by comparison with $j=0$. Put $M=C^J(x)$ and append a shortest relaxed path of length $R=\tau(M)$. Write $P$ for the total length from the initial integer $n$. The two quantities $M,R$ will also be viewed as functions of the starting integer. The ordinary prefix through $J$ cannot have passed through 1 earlier, by the minimum property.

**Theorem.** For some constants $a,b>0$,
$$
 \sup_{N\ge1}\frac1N \sum_{n\le N}
       \left(M(n)^a+\exp(b\sqrt{R(n)})\right)<\infty.          \tag{2}
$$
Every exception lies in that suffix. For uniform $n\in\{1,\dots,N\}$, as $N\to\infty$,
$$
 \sup_{t\in\mathbb R}\left|
   \Pr\!\left(\frac{P(n)-c\ln N}{\sigma\sqrt{\ln N}}\le t\right)
      -\Phi(t)\right|=O((\ln N)^{-1/2}).                      \tag{3}
$$
The same holds for $P-R$. The order in (3) is best possible since $\Phi$ changes by $\gg(\ln N)^{-1/2}$ between consecutive lattice points in a bounded central range.

The result also compares these lengths to an iid passage time within bounded $L^p$ error for every fixed $p$, on each odd dyadic interval. In particular it gives mean $c\ln N+O(1)$ on the full interval. The theorem concerns this policy and does not assert a normal limit for shortest relaxed paths or ordinary hitting times to 1.

As in [timed.md](timed.md), the outside ingredients are [Tao's Fourier estimate as used in the resampling proof](resampling.md) and the quadratic theorem for the relaxed suffix. The latter can again be sharpened as described after (1) in that note.

## The recursion for the policy

Take $x$ uniform odd in $[X,2X)$ and let $L=\ln X$. Throughout, vector laws are compared in $\ell^1$ and a shift of such a law is a translation of its first coordinate. Write $\mathcal P(L)$ for the law of $(P,M)$ here. The same proof works for $(P-R,M)$. The first coordinate is deterministically $O((1+L)^2)$, as is clear from (1) and the quadratic bound.

Use the notation of [the resampling lemma](resampling.md#3-replacing-a-short-prefix-by-a-random-change-of-scale). Take $d=m=\lfloor0.015L\rfloor$, $h=d+m$, $S_d$ the sum of $d$ independent positive geometric variables with masses $2^{-j}$ at $j=1,2,\ldots$, and
$$
 G=\{s\ge d:|s-2d|\le\sqrt d\ln d\},\qquad
 L_s=L+d\ln3-s\ln2.
$$
For all sufficiently large $L$ and $s\in G$ we have $0.9L\le L_s\le0.999L$. For every fixed $A>0$,
$$
 \left\|\mathcal P(L)-\sum_{s\in G}
 \Pr(S_d=s)\left((d+s,0)+\mathcal P(L_s)\right)\right\|_1
 \ll_A L^{-A}.                                                 \tag{4}
$$

Indeed the resampling lemma replaces the observation at the $h$th Syracuse iterate by the observation at the $m$th on the new scale, with physical time charged $d+s$ extra. In each observation we know the odd state reached and the elapsed time, so we can compute the optimizer **restricted to times at or after that observation**. The constant time charge does not affect the location of a restricted minimizer.

In both cases, outside probability $O_A(L^{-A})$, every state of the prefix through that observation has log at least $0.7L$. This follows by the cutoff $Q=\lfloor0.2L\rfloor$ of the lift argument, since fewer than $Q+1$ halvings suffice off the exceptional event. Also in both cases, except with exponentially small probability in $L$, the orbit visits $[1,e^{0.2L}]$ within $13L$ steps, by the power bound in [timed.md](timed.md) applied at the two scales. The value in (1) there is at most $13L+(1+0.2L/\ln2)^2$, strictly less than $(0.7L/\ln2)^2$ for large $L$. Thus restricting the optimizer makes no change on the indicated good event. This proves (4).

## Height of the selected state

We show $\Pr(M>Z)\ll Z^{-a'}$ for some $a'>0$, uniformly on odd dyadic intervals and $Z\ge2$. For $L\le Z^\eta$ and $Z$ large, take the good stages of [the fixed barrier proof](timed.md#a-concentration-estimate-with-a-fixed-lower-barrier) through the first visit to $[1,Z^{1/4}]$. They hold outside probability $O(Z^{-a'})$ by (3) there with $T=(\ln Z)/4$ and sufficiently small $\eta>0$, including odd inputs by a constant-factor comparison. If starting in this target there is nothing to check.

If the minimizer is at or after that visit, comparison of (1) gives $M\le Z^{1/4}$. If before, then the stage containing the minimizing time starts at $w\le M^2$, since all values in the stage are at least $\sqrt w$. The remaining cost to the visit is $O(\ln M)$ by geometric decay of stage bit lengths. Consequently
$$
                (\log_2 M)^2\le O(\ln M)+(1+\tfrac14\log_2 Z)^2 ,
$$
which rules out $M>Z$ for large $Z$.

When $L>Z^\eta$, iterate (4) until first reaching a smaller scale with log at most $Z^\eta$. The errors with $A=1$ sum to $O(Z^{-\eta})$ by geometric decrease of the logarithms. This proves the uniform tail, possibly decreasing $a'$. Integrating it and using $R\ll(1+\ln M)^2$ proves (2) first on odd dyadic intervals and then by summation on the full interval.

## The independent clock

Generate independent shortcut bits $\xi_i$ indexed by the halving number, with $\xi_1=1$ fixed and the rest unbiased. Set
$$
 U_b=\sum_{i=1}^b\xi_i,\quad W_b=b\ln2-U_b\ln3,\quad
 T_b=b+U_b,\quad K_L=\min\{b\ge0:W_b\ge L\},\quad H_L=T_{K_L}.
$$
Every new 1 starts a block. Its length through the zeros before the next 1 has the geometric law in (4), independently from block to block. Put $D=\lambda/2$. Exponential concentration at fixed $b$ implies
$$
             \Pr(K_L>b)\le Ce^{-c_0 b}\qquad(b\ge 2L/D+10)
$$
for absolute constants $C,c_0>0$. In particular $H_L$ is finite almost surely. Wald's identity for the bounded increments after the first, or summation over steps on the event each is reached, gives $\mathbb E W_{K_L}=D\mathbb E K_L+O(1)$. We have
$$
 L\le W_{K_L}<L+\ln2,\qquad
 H_L=(K_L\ln6-W_{K_L})/\ln3,
$$
so $\mathbb E H_L=cL+O(1)$.

For $L/(2D)\le b\le2L/D$ one has
$$
 \Pr(K_L\le b)=\Pr(W_b\ge L)+O(L^{-1/2}).
$$
Indeed each atom $\Pr(K_L=j)$ for $j\ge b/2$ is $O(L^{-1/2})$, since $W_j$ must lie in an interval of length $\ln2$ and the largest mass of a binomial on $j-1$ trials is $O(j^{-1/2})$. After the first crossing the chance to be back below $L$ after $b-j$ steps is $O(e^{-c_1(b-j)})$ by independent increments and the positive drift. Sum over $j$, using just probability at most one for the first crossing before $b/2$.

The [Berry–Esseen inequality](https://arxiv.org/abs/1111.6554) applied to $W_b$ therefore gives
$$
 \Pr(K_L\le b)=
 \Phi\left(\frac{Db-L}{\tfrac12\ln(3)\sqrt b}\right)+O(L^{-1/2})
 =
 \Phi\left(\frac{D^{3/2}(b-L/D)}{\tfrac12\ln(3)\sqrt L}\right)
 +O(L^{-1/2}).
$$
For the last comparison, if the first argument is $v$, the second differs by $O(v^2/\sqrt L)$ with both comparable in absolute value and of like sign. Integrate the normal density between them. Monotonicity gives the approximation also outside the displayed range, and rounding costs $O(L^{-1/2})$. Since the overshoot is bounded, the formula for $H_L$ now gives (3) on the independent model with $\ln N$ replaced by $L$. Indeed $(\ln6/\ln3)(\ln3/2)D^{-3/2}=\sigma$.

## A bounded error coupling

In (4), project onto the time coordinate and complete the subprobability to a probability by putting the missing mass at zero. Call the resulting transform of a family of time laws $\mathcal B$, and write $P_L$ for the time with policy law at log scale $L$. We use the same letters for random variables and their laws where unambiguous. Then
$$
 \|P_L-(\mathcal B P)_L\|_1+
 \|H_L-(\mathcal B H)_L\|_1=O_A(L^{-A}).                      \tag{5}
$$
The first comparison follows from (4). For the second, look at the first $d$ geometric blocks of the independent model. If $S_d=s\in G$ they cost $d+s$ and there has been no possible crossing, since $W_b\le s\ln2<L$ for $b\le s$. The residual bits begin with another 1 and the remaining threshold is exactly $L_s$. The exceptional mass $\Pr(S_d\notin G)$ has arbitrary power decay.

All four laws have $2p$-moment norms $O_p((1+L)^2)$ for each $p\ge1$, by the deterministic bound and the exponential estimate for $K_L$. Couple each pair in (5) by matching common mass. The resulting differences have $p$-moment norm $O_p(1/L)$ by Cauchy–Schwarz with large $A$. To couple the two transformed laws use the same $s$ and recurse at $L_s$, matching the missing masses at zero. The three couplings can be composed by conditioning on shared intermediate variables. By the triangle inequality the $p$-moment norm of the total error is at most $O_p(1/L)$ plus the largest such norm for a child. Stop at any fixed sufficiently large cutoff, using independent samples there. The geometric decrease in $L$ gives a bounded error in every $p$-moment norm, **for one coupling**. Taking expectations proves $\mathbb E P_L=cL+O(1)$.

## Removing the loss in the Gaussian error

A bounded moment coupling alone need not cost just $O(1/\sqrt L)$ on distribution functions. We use the location of each comparison error along the independent trajectory.

Put $F_\ell(u)=\Pr(P_\ell\le u)-\Pr(H_\ell\le u)$. For current log scale $\ell$ above the fixed cutoff, define
$$
 E_\ell(u)=F_\ell(u)-\sum_{s\in G}\Pr(S_d=s)F_{\ell_s}(u-d-s),
$$
where $d,G,\ell_s$ refer to this scale. At or below the cutoff put $E_\ell=F_\ell$. For all scales encountered, including the bounded terminal range, and all $A,B>0$,
$$
 |E_\ell(u)|\le C_{A,B}(1+\ell)^{-A}
      (1+|u|/(1+\ell)^2)^{-B}.                               \tag{6}
$$
Indeed (5) with exponent $2A$ bounds the error uniformly. A separate bound by the last factor with exponent $2B$ follows from moments, since $E_\ell$ is the difference of distribution functions of two laws at the cutoff, and a sum of two such differences at higher scales. The terms at zero from completing the laws cancel. For negative $u$ all these functions vanish. Take the geometric mean.

Expand the recursion for $F_L(t)$. At each active node use the independent shortcut bits, consuming $d$ geometric blocks and continuing only for $s\in G$. A node reached after $b$ shortcut steps has current scale $\ell=L-W_b$, elapsed time $T_b$ and contributes $E_\ell(t-T_b)$ inside the expectation. Include its contribution even if its children are not reached. Including the root at $b=0$, the sum of the expected contributions equals $F_L(t)$ by the finite recursion.

Those nodes with $\ell>L/2$ cost $O_A(L^{-A})$ in total by geometric decrease. At all other nodes $b\ge L/(2\ln2)$, since $W_b\le b\ln2$. Sum the absolute bounds (6) over **all** pairs $(b,a)$ of integers with
$$
 b\ge L/(2\ln2),\qquad 0\le\ell=L-b\ln2+a\ln3\le L/2,
$$
using the weight $\Pr(U_b=a)\ll L^{-1/2}$. This dominates the required expectation because any node at step $b$ has such a count $a$, and no $b$ occurs twice on one branch. The possible dependence of the node event on later bits is harmless.

For $j=0,1,\ldots$ and any integer $i$ the simultaneous conditions
$$
       j\le\ell<j+1,\qquad i\le t-b-a<i+1
$$
allow $O(1)$ integer pairs, since the linear map has determinant $\ln6\ne0$. The sum of the second factor in (6) over bins $i$ is $O((1+j)^2)$ for $B=2$. Sum now over $j$ with $A=5$. This proves
$$
                 \sup_t|F_L(t)|\ll L^{-1/2}.
$$
Together with the independent estimate it gives the claimed normal law for odd dyadic inputs.

## Passing to the full interval

Decompose $n=2^i x$, then subdivide odd $x\le\lfloor N/2^i\rfloor$ into dyadic intervals with upper endpoints $(\lfloor N/2^i\rfloor+1)2^{-j}$ for $j=0,1,\ldots$, using singletons at the bottom. The weight of a nonempty piece is $O(2^{-i-j})$ and its log scale is $L=\ln N+O(i+j+1)$. Thus the dyadic mean estimates, adding the initial $i$ halvings, yield $c\ln N+O(1)$.

In (3), pieces with $L<\frac12\ln N$ cost a negative power of $N$ in probability. For the rest, shifting the normal center by $O(i+j+1)$ and changing the variance by that order costs $O((i+j+1)/\sqrt{\ln N})$ in uniform distance. This follows directly from boundedness of the normal density and its product with the argument. The weighted errors are summable with the desired bound, proving (3).

As in [the coupling note](coupling.md#scope-and-earlier-work), the prior literature includes normal and functional limits attributed to Leen. The method here is a deduction from the specified older analytic input, and no claim of priority or formal verification is made.
