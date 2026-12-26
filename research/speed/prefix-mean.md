# Prefix bias, pressure and the lower tail of optimal up counts

This guide continues [the return and averaging argument](return.md). All logarithms are natural. Let $A_n(x)$ be the least number of ups for exactly $n$ halvings, ending anywhere. The input for the unconditional law is uniform on $0\le x<2^n$. Write $\mu=\inf_{n\ge1}\mathbb E A_n/n$. The relevant namespace is `Bounds.BasinMean` except for the final `Bounds.Rejoin` corollaries. These results concern the optimum with a prescribed halving count. See [the density speed guide](lean.md) for transfer to total operations on positive inputs.

The main quantitative conclusions are the all-prefix bias bound in Section 1, bounded pressure error after arbitrary conditioning in Section 3, uniform logarithmic error for every lower tail in Section 4, and a family of finite tests characterizing $\mu$ in Section 5.

## 1. Two fixed cut fractions give a power rate

For $0\le d<2^i$ and uniform fresh $n$-bit input $X$ write
$$
 Z_n=A_{i+n}(d+2^iX)-A_i(d)-\mu n,\qquad
 g_n=\mathbb E A_n-\mu n,\qquad b_n=\mathbb E[(\mathbb E A_n-A_n)_+].
$$
The prefix $i,d$ is suppressed in $Z_n$. In the formalization these are `inc`, `gap` and `loss`. At the empty prefix $Z_n$ is `score`. For all prefixes $-n\le Z_n\le n$ and $\mathbb E Z_n\le g_n$, by following any optimal prefix and using the odd multiplier on the fresh bits. The centered increments add exactly when exposing successive bits. In particular $0\le g_{a+b}\le g_a+g_b$.

The one input to the rate argument is [`Averaged`](../../Bounds/BasinAveraged.lean), proved in [`Rejoin.averaged`](../../Bounds/RejoinAverage.lean). For every integer $Q\ge1$ there are $H\ge1$ and $M$ such that for every $m\ge M$, every prefix and all real $U,V$,
$$
 \left.\begin{array}{rl}
 \mathbb E[(g_s-Z_s)_+]&\le U\\
 b_{m-s}&\le V
 \end{array}\right\}\quad(0\le s\le\lfloor m/Q\rfloor)
 \quad\Longrightarrow\quad g_m-\mathbb E Z_m\le10000U+HV+1 .
$$
The expectation in the first line uses that same prefix and $s$ fresh bits. Both $H$ and $M$ may depend on $Q$. The proof exploits the fact that the coefficient 10000 does not. In particular one cannot replace it by a generic cost that grows rapidly with $Q$.

### State and martingale estimates

For a constant $C\ge1$, [`State C n D`](../../Bounds/BasinAveragedBand.lean) means that for **all** $m\le n$ and **all** prefixes
$$
 g_m\le D,\qquad \mathbb E Z_m\ge-CD,\qquad
 \mathbb E Z_m^2\le(10CD)^2 .
$$
The initial state holds for $n=D=1$. Fix $L\ge2$, $0<\varepsilon\le1/4$ and put
$$
 N=Ln,\quad u=D/n,\quad B=uN=LD,\quad E=\varepsilon B .
$$
Take $C\le\varepsilon L$, $500C^2\le\varepsilon^2 L$. Every horizon $m\le N$ can be decomposed into at most $L$ successive blocks, each of length $n$ except for one possibly shorter initial block. Every conditioning after an exposed block is again one of the prefixes in the state. For the upper side center each block by $D$, for the lower side center its negative by $CD$. Each centered increment $Y$ has nonpositive conditional mean and conditional second moment at most $500(CD)^2$. For every previous total $z$,
$$
 ((z+Y)_+)^2\le (z_+)^2+2z_+Y+Y^2 .
$$
The cross term has nonpositive average. The sum of the second-moment charges is bounded by $E^2$. A shorter initial block adds at most $D$ or $CD$ beyond the proportional charge, and both are at most $E$. Thus for every $m\le N$ and every prefix,
$$
 \mathbb E[(Z_m-um-E)_+^2]\le E^2,\qquad
 \mathbb E[(-Cum-E-Z_m)_+^2]\le E^2 .
$$
This is `Band`. The two-sided second moment bound for the next state follows directly from these two estimates, using $E\le B/4$. In particular no second-moment version of the averaged comparison is needed.

### Cost of an averaged cut

[`BasinAveragedCut`](../../Bounds/BasinAveragedCut.lean) first deduces
$$
 g_m\le um+2E,\quad b_m\le um-g_m+3E,\quad
 \mathbb E[(g_m-Z_m)_+]\le(C+1)um+4E.
$$
The equality of the expectations of the two centered positive parts is important for $b_m$. For any $s\le m$, subadditivity also gives $g_{m-s}\ge g_m-us-2E$, hence $b_{m-s}\le um-g_m+5E$. Choose $R\ge0$ with $10000(C+1)\le RQ$. For $M\le m\le N$ the cut inequality yields
$$
 g_m-\mathbb E Z_m
 \le RB+H(um-g_m)+(40000+5H)E+1. \tag{1}
$$
The same bound holds with $g_m$ on the left when $m>0$. Indeed, if the right hand side is $t$, the uniform lower bound $\mathbb E Z_m\ge g_m-t$ can be repeated $k$ times to give $k(g_m-t)\le g_{km}$. Comparing with $g_{km}\le m g_k$ and taking the infimum of $g_k/k$ proves $g_m\le t$. This is `squeeze_gap`. Neither independence of different optimal increments nor advance knowledge of an optimizing suffix is assumed.

### Choosing constants in order

In [`BasinAveragedScheme`](../../Bounds/BasinAveragedScheme.lean) take $Q_1=100000$ first, obtain $H_1,M_1$, and set $C=10H_1$. Next take $Q_2>100000(C+1)$ and obtain $H_2,M_2$. Set
$$
 \varepsilon=\frac1{10(40001+5H_1+5H_2)} .
$$
Choose a single integer $L\ge2$ so large that
$$
 \max(C,M_1,M_2)\le\varepsilon L,\qquad 500C^2\le\varepsilon^2 L.
$$
Here $D$ denotes the current error allowance, independent of the symbol $D$ for the pressure estimate in Section 5. The proof maintains $D\ge1$, so $E\ge\max(1,M_1,M_2)$. The last two terms of (1) total at most $B/10$ at either cut.

* Use $Q_1$ and $R=C/5$ in (1). Since $0\le g_m$ and $um\le B$, we get $\mathbb E Z_m\ge-C(B-E)$.
* Use $Q_2$ and $R=1/10$, now with $g_m$ on the left. If $g_m>B-E$, the residual term $H_2(um-g_m)$ is at most $H_2E\le B/10$. This contradicts $B-E\ge3B/4$. Thus $g_m\le B-E$.

In each use, $m<M_j$ is handled instead by the trivial bounds with $m\le E$. Combining the estimates gives `State C (L*n) ((1-ε)*(L*D))`. Iterate through $n=L^k$ and round an arbitrary horizon up to such an $n$. [`BasinAveragedRate`](../../Bounds/BasinAveragedRate.lean) takes
$$
 \delta=-\log(1-\varepsilon)/\log L,\qquad K_0=CL ,
$$
obtaining $|\mathbb E Z_n|\le K_0 n^{1-\delta}$ uniformly over every positive $n$ and every prefix. [`Rejoin.bias` and `Rejoin.rate`](../../Bounds/RejoinRate.lean) discharge the averaged hypothesis. The conditional route through `Domination C` in [`BasinMean`](../../Bounds/BasinMean.lean) requests one **constant** for the entire conditional CDF at all horizons. That stronger premise remains open. It is absent from these final results.

## 2. Pressure from the polynomial comparison

Define
$$
 \ell_n(\theta)=\log\mathbb E e^{-\theta A_n},\qquad
 P(\theta)=\sup_{n\ge1}\ell_n(\theta)/n,\qquad \theta\ge0 .
$$
This part uses only [`Rejoin.polynomial`](../../Bounds/RejoinPolynomial.lean). Fix an admissible $K\ge1$ in that theorem, giving the conditional CDF a factor at most $K(n+1)^2$ relative to the unconditioned length-$n$ CDF. For nonnegative decreasing functions the same factor follows by summing CDF layers. In the opposite direction the odd multiplier gives a stochastic comparison with factor 1. Taking $f(j)=e^{-\theta j}$ and conditioning on the first $i$ bits gives
$$
 \ell_i+\ell_n\le\ell_{i+n}\le\ell_i+\ell_n + F_n,\qquad
 F_n=\log K+2\log(n+1).
$$
Repeat to a common multiple, bounding $\ell_{mn}$ from below by $n\ell_m$ and from above by $m(\ell_n+F_n)$. Thus for every positive $n$, **uniformly in the entire half-line** $\theta\ge0$,
$$
 \ell_n(\theta)/n\le P(\theta)\le\ell_n(\theta)/n+F_n/n .
$$
See [`BasinPressure`](../../Bounds/BasinPressure.lean), then `laplace` and `laplace_limit` in [`BasinPressureLimit`](../../Bounds/BasinPressureLimit.lean).

## 3. Fixed-tilt pressure with bounded additive error

Write $M_n(\theta)=\exp\ell_n(\theta)$. The polynomial comparison above can be replaced by a constant at any fixed positive tilt. For some absolute integer $J$ define
$$
 q=\exp(-\min(\theta,2)/8),\qquad
 G_J(\theta)=1+\frac{e^2(J+3)}{(1-q)^2}.
$$
This is $O((1+1/\theta)^2)$ on $\theta>0$. In [`BasinPressureRestart`](../../Bounds/BasinPressureRestart.lean), `restart_compare` says that the Laplace moment of the **uncentered** additional up count satisfies
$$
 M_n(\theta)\le
 \mathbb E\exp[-\theta(A_{i+n}(d+2^iX)-A_i(d))]
 \le G_J(\theta)M_n(\theta).
$$
The bound holds uniformly in the prefix length and value, including $i=0$. Repeating the common-multiple proof from Section 2 gives $0\le nP(\theta)-\ell_n(\theta)\le\log G_J(\theta)$. Even after conditioning, the log moment of the additional count differs from $nP(\theta)$ in absolute value by at most $\log G_J(\theta)$. These are `bounded_pressure` and `bounded_restart_pressure` in [`BasinPressureUniform`](../../Bounds/BasinPressureUniform.lean).

Here is why exponential weighting pays for the displacement at the first crossing.

* Set $t=A_{i+n}(d+2^iX)-A_i(d)$, $v=\min(\theta,2)$. For a single halving the uniform one-bit input requires zero ups at 0 and one up at 1. Thus $M_1(\theta)\ge e^{-v/2}$ by Jensen for $\theta\le2$ and $1/2\ge e^{-1}$ otherwise. Supermultiplicativity gives $M_k(\theta)\ge e^{-vk/2}$ for every $k$. The case $3^t>2^n$ costs at most $M_n(\theta)$ pointwise since $t\ge n/2$.
* Otherwise the [first crossing construction](return.md) gives $k\le n$ and $p$ with $1\le 2^k/3^p\le2$. This forces $p=\lfloor\log_3(2^k)\rfloor$ and $p\ge 5k/8-1$ by $3^5\le 2^8$. Retaining $k$ in the displacement estimate, [`BasinPressureGate`](../../Bounds/BasinPressureGate.lean) bounds the endpoint at the crossing by one of just $J+2k+1$ consecutive integers starting at
  $$
   \left\lfloor\frac{3^{A_i(d)+p}(d+2^iX)}{2^{i+k}}\right\rfloor.
  $$
  An endpoint $y$ in that list satisfies $p+A_{n-k}(y)\le t$. For fixed $k$, a fixed offset and fixed low $k$ bits of $X$, increasing the remaining integer by one shifts this candidate endpoint by a power of three, hence by an odd integer. Therefore its remaining cost has the unconditioned law on $n-k$ bits. This does not require any assumption about how $k$ or the offset was chosen.
* Summing the upper bounds for every candidate is inexpensive. [`BasinPressureDiscount`](../../Bounds/BasinPressureDiscount.lean) uses
  $$
   e^{-\theta p}M_{n-k}(\theta)
       \le e^2 q^k M_n(\theta),\qquad
   \sum_{k=0}^n(k+1)q^k\le(1-q)^{-2}.
  $$
  The lower comparison follows by concatenating an optimal prefix and an optimal continuation on the odd affine image.

## 4. Uniform logarithmic error in lower-tail asymptotics

Define $q_n(t)=\log\Pr(A_n\le t)$ on integer budgets $t\ge0$, and
$$
 R(p)=\inf_{\theta\ge0}\{P(\theta)+p\theta\},\qquad p\ge0 .
$$
These are `logCDF` and `envelope`. The count for budget zero is positive since the zero residue uses only halvings. Our sign convention makes $R$ nonpositive. [`BasinPressureSharp`](../../Bounds/BasinPressureSharp.lean) proves `sharp_cdf`, with an absolute constant $C$,
$$
 0\le nR(p)-q_n(\lfloor pn\rfloor)\le C+13\log(n+1)
 \quad(n\ge1,\ p\ge0).
$$
The error is additive on the log scale, or a polynomial multiplicative factor for the probability. It is uniform even at the endpoints and for thresholds depending on the sample size. [`BasinPressureConditional`](../../Bounds/BasinPressureConditional.lean) proves `conditional_cdf`, with another absolute constant $C'$,
$$
 \left|\log\Pr\big(A_{i+n}(d+2^iX)-A_i(d)\le pn\big)-nR(p)\right|
       \le C'+13\log(n+1).
$$
Here $X$ is uniform on $0,\ldots,2^n-1$, $i\ge0$ is arbitrary and $0\le d<2^i$. This follows from `sharp_cdf` and the two stochastic comparisons in [the return guide](return.md).

### Proof by a tilted median and complementary prefix lengths

The lower bound on $nR(p)-q_n$ is immediate by exponential tilting. The other direction is the main point. Use the admissible polynomial comparison constant $K$ of Section 2. For now fix an integer budget $t$. The following steps are formalized in [`BasinPressureMedian`](../../Bounds/BasinPressureMedian.lean).

1. Under the probability law with density proportional to $e^{-\theta A_n}$ on the dyadic inputs, choose $\theta\ge0$ so $\Pr_\theta(A_n\le t)\ge1/2$ and either $\theta=0$ or $\Pr_\theta(A_n>t)\ge1/2$. This follows by continuity of finite sums. At $\theta=n\log2$, each input above budget has weight at most $2^{-n}$ while the input zero has weight one.
2. Put $B_n=4K(n+1)^4$. Call an input good if every prefix length $0\le k\le n$ satisfies
   $$
    M_k(\theta)\le B_n\,e^{-\theta A_k(x)}\Pr(A_k\le A_k(x)).
   $$
   The probability on the right uses a **fresh uniform** input at length $k$. Good inputs have tilted probability at least $3/4$. Indeed, for a fixed $k,j$ the unnormalized tilted mass on $A_k=j$, with the uniform averaging factor included, is at most
   $$
   e^{-\theta j}\Pr(A_k\le j)\, K(n-k+1)^2 M_{n-k}(\theta).
   $$
   This follows by conditioning on the low $k$ bits and applying Section 2 to the remaining bits. If that pair fails the goodness inequality, divide by $M_n\ge M_kM_{n-k}$ to get a tilted probability at most $1/[4(n+1)^2]$. There are at most $(n+1)^2$ pairs. This is `select_quality`.
3. Pick a good $x$ with $A_n(x)\le t$. If $\theta=0$, goodness at $k=n$ already gives $\Pr(A_n\le t)\ge1/B_n$. Otherwise pick a good $y$ with $A_n(y)>t$. Some $k$ satisfies
   $$
     A_k(x)+A_{n-k}(y)=t .
   $$
   Indeed the sum begins above $t$ and ends at or below it. It falls by at most one at each step because $0\le A_{j+1}(z)-A_j(z)\le1$.
4. Concatenate the two **cumulative events** at the resulting budgets. Their probability product is a lower bound for $\Pr(A_n\le t)$ by [`Rejoin.concat`](../../Bounds/RejoinSum.lean), which uses the odd lift for fresh bits. This argument uses $x,y$ to choose budgets. It does not need to join their two particular optimizing paths. Goodness gives
   $$
      q_n(t)\ge \ell_k+\ell_{n-k}+\theta t-2\log B_n
       \ge nR(t/n)-2F_n-2\log B_n .
   $$
   Here $F_n=\log K+2\log(n+1)$ from Section 2. The two losses of $F_n$ come from comparing $\ell_n$ to the split moments and comparing $\ell_n$ to $nP$.
5. To pass to arbitrary $p$, put $t=\lfloor pn\rfloor$. The envelope is nondecreasing, so $R(p)\le R((t+1)/n)$. The one-step cost satisfies $q_n(t+1)\le q_n(t)+\log(n+1)$. To see this, partition by the number $s$ of initial halvings before the first up, counting a word of only halvings with $s=n$. The original input is $2^s z$. After one up the remaining problem has at most $t$ ups and $n-s$ halvings starting at $3z+1$. For the all-halving word this final test has zero remaining horizon, so it holds automatically. The odd affine multiplier permutes the $n-s$ bits of $z$. Each $s$ therefore contributes at most $\#\{z<2^{n-s}:A_{n-s}(z)\le t\}$ inputs, which is at most the analogous count for $n$ by prefixing $s$ zero bits. This yields the stated constant 13 since $2F_n+2\log B_n=2\log4+4\log K+12\log(n+1)$.

### A separate two-point argument

A different finite-dimensional argument gives a weaker error bound but directly describes how to mix two block budgets. For $p\ge0$ and all integers $n,m\ge1$,
$$
 0\le R(p)-q_n(\lfloor pn\rfloor)/n
 \le\frac{\log K+3\log(m+1)}m+\frac{2m\log2}n . \tag{2}
$$
For example, $m=\lceil\sqrt{n\log(n+1)}\rceil$ yields an $O(\sqrt{\log(n+1)/n})$ error in (2), uniform in $p$. The formal results are `effective_cdf`, `uniform_cdf` and `cdf_limit` in [`BasinPressureLimit`](../../Bounds/BasinPressureLimit.lean). The bound controls logarithms divided by $n$. It allows a subexponential multiplicative discrepancy in the probability.

Here is the lower-bound proof for the probability. The upper bound is immediate by exponential tilting.

1. For each $\theta\ge0$ the finite sum defining $\ell_m$ is at most $m+1$ times its largest term when grouped by $A_m$. Bound each point mass by its cumulative probability. With the pressure bracket this gives some $j\in\{0,\ldots,m\}$ satisfying
   $$
   z:=mR(p)-\log K-3\log(m+1)\le q_m(j)+\theta(pm-j).
   $$
   See `type_test` in [`BasinPressureCDF`](../../Bounds/BasinPressureCDF.lean).
2. The finite affine functions on the right admit a *two-point* mixture at the target mean. Namely there are $i\le j$ and $0\le a\le1$ with
   $$
    (1-a)i+aj\le pm,\qquad (1-a)q_m(i)+a q_m(j)\ge z.
   $$
   If no single index at or below $pm$ works, take the largest intercepting tilt $B=\max_{j>pm}(q_m(j)-z)/(j-pm)$. Such a $j$ exists with nonnegative quotient by testing at zero. Every tilt above $B$ needs an index at or below $pm$. By finiteness, one such index also works at $B$. Combining it with a maximizing $j$ cancels the tilt at mean $pm$. This argument needs no differentiability and works even when $pm=0$. See `linear_pair` in [`BasinPressureDual`](../../Bounds/BasinPressureDual.lean).
3. Use $k=\lfloor n/m\rfloor$ copies, $\lfloor ka\rfloor$ at threshold $j$, and the rest at threshold $i$. Rounding down preserves the budget and loses at most $m\log2$ in the log probability. On the residual $n-km$ bits ask for zero ups, losing at most another $m\log2$. Concatenation multiplies the probability lower bounds via an odd affine permutation of the new bits. Use $R(p)\le0$ and $\log K\ge0$ to obtain (2). This is `mix_CDF` through `cdf_bound`.

## 5. Power control at zero and finite tests for the mean

[`BasinPressureSlope`](../../Bounds/BasinPressureSlope.lean) uses the all-prefix bias result. There are absolute $D\ge1$ and $\eta>0$ with
$$
 0\le P(\theta)+\mu\theta\le D\theta^{1+\eta}\qquad(\theta>0).
$$
For the first inequality use $\log\mathbb E e^{-\theta A_n}\ge-\theta\mathbb E A_n$ and take the supremum. For the second take $m=\lceil\theta^{-1/(1+\delta)}\rceil$, $\eta=\delta/(1+\delta)$ and $u=\theta m$. When $\theta^\eta\le1/2$, elementary rounding gives $m^{-\delta}\le u\le2\theta^\eta\le1$. The conditional mean on an $m$-bit block has absolute value bounded by $K_0um$ after centering. Since $|\theta Z_m|\le u$, the conditional logarithmic exponential moment is at most $\theta K_0um+u^2$. Repeating this estimate via [`mgf_of_mean`](../../Bounds/BasinMeanMGF.lean), with at most $u$ for a residual block, proves the upper bound after division and passage to the limit. For larger $\theta$ use $P\le0$ and $\mu\le1/2$.

In particular the right derivative at zero is $-\mu$. Also $R(p)=0$ for $p\ge\mu$, whereas choosing $\theta=((\mu-p)/(2D))^{1/\eta}$ for $0\le p<\mu$ gives
$$
 \Pr(A_n\le pn)\le \exp\!\left[-c n (\mu-p)^{1+1/\eta}\right],
 \qquad c=\tfrac12(2D)^{-1/\eta}.
$$
The declarations are `right_slope`, `negative_iff` and `moderate`. The displayed tail estimate holds at **all** positive horizons and all such thresholds simultaneously.

For a fixed admissible $K$, [`BasinPressureWitness`](../../Bounds/BasinPressureWitness.lean) defines the finite lower certificate
$$
 W_n=-\frac{\ell_{n^2}(1/n)+\log K + 2\log(n^2+1)}{n},\qquad n\ge1 .
$$
The pressure bracket and slope estimate imply
$$
 W_n\le\mu\le W_n+\frac{\log K+4\log(n+1)}n +D n^{-\eta}.
$$
Consequently $p<\mu$ if and only if $p<W_n$ for some positive integer $n$. The upper tests $\mathbb E A_m/m$ also converge to $\mu$. This characterizes the threshold with finite tests once $K$ is given. The proof does not provide a useful numerical constant or an efficient evaluation algorithm. The raw expression uses $2^{n^2}$ inputs. The comparison constant comes from `Rejoin.price` applied to a displacement bound, and the statements quantify existentially over an admissible $K$. No evaluation of these lower tests is used in the repository's numerical speed claims.

## 6. Audit and related results

The elementary reduction from an abstract averaged comparison to a power rate uses only the standard Lean logical axioms. The discharged results use [the one-target finite cover](../../Bounds/RejoinSearch.lean) and the upstream criterion. The main discharged axiom reports include `Lean.ofReduceBool` and `Lean.trustCompiler` from native Boolean checks. There is no separate external large-deviation assumption. The threshold exponent and sample-size constants are very conservative.

For the transfer from a power bias to simultaneous deviation estimates and then a power improvement in the error around the optimum time, see [`BasinBiasTime`](../../Bounds/BasinBiasTime.lean). Those are high-density statements. They do not imply a logarithmic upper bound for every input. The separate ordinary invariant-set results are in [the basin guide](basin-lean.md).
