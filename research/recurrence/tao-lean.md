# Lean proof of weighted Syracuse Fourier decay

[Bounds.Tao.fourier](../../Bounds/LadderTaoFourier.lean) and
[Bounds.Tao.joint](../../Bounds/LadderTaoJoint.lean) use only propositional
extensionality, choice and quotient soundness. They are independent of
the relaxed reachability certificate. Compare
[Tao, §7](https://arxiv.org/abs/1909.03562) and the discussion of prior
work in [resampling](../audit/resampling.md). The formal proof uses
paired binary bits and a shift of the binomial up-count. No priority
claim is intended.

## Statements

Let $W_{b,r}$ consist of the $r$-element subsets $w$ of $[0,b)$
containing zero, admitting the empty word for $(b,r)=(0,0)$.
Define

$$
 v(w)=\sum_{i\in w}2^i3^{\#\{j\in w:j>i\}},\qquad
 u_{b,r}(w)=2^{-b}v(w)\bmod 3^r.
$$

An ordinary path from odd $x$ to odd $y$ with up positions $w$,
counted by preceding halvings, satisfies $2^b y=3^r x+v(w)$.
Reading $i\in w$ in decreasing order, $b-i$ are the successive
arrival times $S_j$ of ones in a fair bit sequence stopped at its
$r$-th one. The word has weight $2^{-b}$ and residue
$\sum_{j=1}^r3^{j-1}2^{-S_j}$ modulo $3^r$.

For $3\nmid k$, $A\in\mathbb N$, uniformly in $B,r,k$, we prove

$$
 \sum_{b<B}\left|2^{-b}\sum_{w\in W_{b,r}}
 \exp\left(2\pi i k u_{b,r}(w)/3^r\right)\right|
 \le C_A(1+r)^{-A}.
$$

Taking norms before summing retains the count $b$. For $R=d+m$,
$1\le d$, $9d\le m$ and $0\le g\le1$, our
[joint estimate](../../Bounds/LadderTaoRes.lean) is

$$
 \begin{aligned}
 &2^{-b}\sum_{s=0}^b |W_{s,d}|
  \sum_{w\in W_{b-s,m}}\frac1{3^d}\sum_{j<3^d}
       g\bigl(u_{b-s,m}(w)+3^m j\bigr)\\
 &\qquad\le 2^{-b}\sum_{w\in W_{b,R}}g\bigl(u_{b,R}(w)\bigr)
           +C_A' m^{-A}.
 \end{aligned}
$$

This one-sided form suffices for the [integer lift](../../Bounds/LiftLaw.lean).
[Translate](../../Bounds/LadderTaoEstimate.lean) also bounds the absolute
change under each translation by a multiple of $3^m$, against any
unit-disc test of $v(w)$ modulo $3^R$.

## The Fourier argument

Let $F(r,k)$ be the left side of the first estimate, padded to one for
$r\le1$. It is periodic in $k$ and at most one.
[Expose two bits](../../Bounds/LadderTaoPair.lean), writing $4a\equiv k\bmod 3^r$.
For $r\ge2$,

$$
 F(r,k)\le\frac{F(r,a)+2w(r,k)F(r-1,a)+F(r-2,a)}4.
$$

The mixed choices $01,10$ feed the same subproblem with phases
differing by $a/3^r$ turns. Thus $w\le1$, and we can take
$w=9999/10000$ unless the centered representative of $a$ has
magnitude at most $3^r/32$.

Bound the supremum of $(1+r)^A F(r,k)$ at primitive frequencies up to
a fixed maximum precision by $C$. We get a strict improvement to
$\beta C$, $\beta<1$, at every $r$ above a threshold independent of
the maximum. This closes the
[weighted estimate](../../Bounds/LadderTaoWeight.lean).

Center $k$ modulo $3^r$ and write $k=4^h u$, $4\nmid u$.
Then $5h\le4r$ since $3^5<4^4$.

* For bounded $h$, along every branch a mixed discount is available
  within $h+1$ pairs. Indeed, absence of the discount forces exact
  divisibility by four and the quotient remains centered even after
  reducing precision by two trits. This gives a fixed saving, and
  the weight ratio tends to one.
* For large $h$, [ignore discounts](../../Bounds/LadderTaoFrame.lean)
  during those $h$ pairs. The result is bounded by the average of
  $F(r-I,u)$ with $I\sim\mathrm{Bin}(2h,1/2)$, saturating subtraction
  at zero. The tail $6I>7h$ costs exponentially little even after
  paying $(3h)^A$ for the weights. Otherwise, for a further fixed
  $T$ pairs the trit ratio stays below $30$ and $|u|\le3^{r-I-2T}$.
  It suffices to make the mean attenuation through $T$ pairs less
  than $1/(4\cdot30^A)$.

After $j$ further pairs with $z$ ones, the frequency $k'$ satisfies
$4^j k'\equiv u\bmod 3^{r-I-z}$. For $j\ge2$ absence of the discount
implies that for some integer $q$,

$$
 16|q|\le4^{j+1},\qquad q3^r\equiv u3^{I+z}\pmod{4^{j+1}}.
$$

Use this necessary condition to upper bound each attenuation factor.
The shift $I\mapsto I+4^{j-1}$ preserves all earlier tests, but
the displayed test cannot hold at both points. In fact

$$
 3^{4^{j-1}}=1+4^j p_j,\qquad p_j\ \text{odd}
$$

by induction from $j=2$. The two $q$ values would agree modulo
$4^j$ and be so small they are equal, forcing $4\mid u$.
See the [residue shift](../../Bounds/LadderTaoResidue.lean).

Consequently the sum of two shifted $(j+1)$-pair majorants is at
most $2\rho$ times the $j$-pair majorant, where
$\rho=(3+9999/10000)/4<1$. The binomial average is asymptotically
invariant under every fixed shift, uniformly over tests bounded by one.
For $Pf(i)=(f(i)+f(i+1))/2$ the
[variance proof](../../Bounds/LadderTaoMean.lean) gives

$$
 (n+1)(P^n f(i)-P^n f(i+1))^2\le
 4\big[P^{n+1}(f^2)(i)-(P^{n+1}f(i))^2\big].
$$

Average the pair inequality and iterate at fixed $T$ to obtain
$\rho^{T-2}+o(1)$ as $h\to\infty$. See
[pulse](../../Bounds/LadderTaoPulse.lean) and
[large valuation](../../Bounds/LadderTaoLong.lean).

## Joint transfer

An extra factor $3^p$ in the frequency is absorbed by
[reindexing the entire envelope](../../Bounds/LadderTaoHigh.lean).
For the joint estimate take $\ell=\lfloor8R/5\rfloor+1$,
so $2^\ell\ge3^R$. When $b>\ell$, split off the first $\ell$ bits
in reverse order and keep their up-count $j$ fixed. With $s=b-\ell$
the numerator splits as $2^s v_{\rm prefix}+3^j v_{\rm suffix}$.

* Slices $8j\ge7R$ have exponentially small mass by the
  [binomial moment](../../Bounds/LadderTaoTruncate.lean) with tilt $9/8$.
  The same estimate handles $b\le\ell$ directly.
* Truncate $v_{\rm prefix}\le2^\ell P$ with $P=R^{A+2}$. The
  first moment bounds the discarded proportion by $\ell/P$.
  At fixed $j$, the integer prefix value determines its word by
  [parity peeling](../../Bounds/LadderTaoPrefix.lean). Each residue
  therefore occurs at most $1+2^\ell P/3^R$ times.
* In Fourier inversion for a translated test minus the original,
  only $3^d\nmid k$ remain. The suffix has effective trit precision
  at least $R-j-d\ge R/40$. Apply the uniform Fourier estimate at
  exponent $2A+3$ to the suffix. For the prefix and the test,
  [Cauchy–Schwarz and the energy bound](../../Bounds/LadderTaoConvolution.lean)
  cost at most $P+1$ after normalization. Sum over $j$.

Finally average the translations. The projection then counts
[concatenated words](../../Bounds/LadderTaoPartition.lean) from
$W_{s,d}$ and $W_{b-s,m}$ with the high $d$ trits uniform.
Nonnegative tests only require the injection proved there.
