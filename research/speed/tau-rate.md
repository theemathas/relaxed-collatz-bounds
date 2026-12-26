# A shrinking window for the optimal relaxed time

All results in this note are proved in Lean. Write $A_b(x)$ for the
minimum number of ups needed to execute $b$ halvings, allowing any
endpoint. As in the [exact speed theorem](lean.md), put
$$
  \mu=\inf_{b\ge1}\frac{\mathbb E A_b}{b},
  \qquad D(p)=\log 2-p\log 3,\qquad s_*=\frac{1+\mu}{D(\mu)}.
$$
In this expectation the input is uniform in $[0,2^b)$. Logs are natural.

## Results

The three declarations below are in
[Bounds.BasinMean](../../Bounds/BasinBiasTime.lean).

- **tau_rate**. Some positive integer $k$ and constants $A,c>0$
  satisfy, for all sufficiently large $N$,
  $$
  \#\{1\le x<N:|\tau(x)-s_*\log x|\ge A(\log x)^{1-1/k}\}
  \le N\exp(-c(\log N)^{1/k}).
  $$
  The formal count includes zero, so dropping it can only decrease
  the left side. This is a power saving in the width of the typical
  time window. It gives no uniform logarithmic bound.
- **restart_rate**. Fix any nonnegative $i$, $0\le d<2^i$, and let
  $X$ be uniform in $[0,2^n)$ for $n\ge1$. For absolute $A,\eta,C>0$,
  $$
  \Pr\!\left(
  |A_{i+n}(d+2^iX)-A_i(d)-\mu n|\ge A n^{1-\eta}
  \right)\le (1+C)e^{-n^{1/4}}.
  $$
  This allows the optimizer to reconsider the entire path after
  seeing the fresh bits. The second term subtracts an independently
  minimized up count on the low bits. All three constants are
  independent of the length and content of the prescribed prefix.
- **prefix_rate** specializes the second result to $i=d=0$.
  Constants in different assertions need not be the same.

The original [fixed-tolerance tails](lean.md) can give smaller
exceptional sets than the new time bound for errors of order
$\epsilon\log x$ with fixed $\epsilon>0$. The gain here is that
the relative tolerance vanishes at a power rate.

## Proof

1. The [averaged comparison and iteration](return.md) give
   [Rejoin.bias](../../Bounds/RejoinRate.lean), a bound
   $|\mathbb E Z_m|\le K m^{1-\delta}$ on the centered increment
   $Z_m=A_{i+m}(d+2^iX)-A_i(d)-\mu m$ after every fixed past.
   The comparison requires no uniform constant bound for every
   individual lower-tail probability.
2. Choose the largest $m=2^a$ with $m^4\le n$ and let
   $v=\max(1/2,2^{-\delta})^a$, so $vm\ge1$ and
   $vn^\eta\le2$ for some fixed $\eta>0$. For $t=\pm v/m$,
   $|tZ_m|\le v\le1$. The linear term of $\exp(tZ_m)$ has
   conditional mean at most $Kv^2$ and the remainder is bounded
   by $v^2$. Iterating by conditioning, including a final partial
   block, gives
   $$
     \mathbb E e^{tZ_n}\le
     \exp\!\big((10C+1)|t|vn+v\big),\qquad C=K+1.
   $$
   This uses the exact telescoping identity for differences of
   optima, without any independence of those optima.
   Since $|t|vn\ge n/m^3\ge n^{1/4}$, the exponential Markov
   inequality proves the two tails. See
   [mgf_conditioned](../../Bounds/BasinMeanMGF.lean),
   [window_of_mgf](../../Bounds/BasinMeanTails.lean) and
   [restart_tail](../../Bounds/BasinBias.lean).
3. Choose an integer $j\ge4$ with $j\eta\ge1$, put
   $k=2j+1$, $u=(\log N)^{1/k}$, $h=\lceil20u^j\rceil$. A state
   is bad if $|A_b-\mu b|\ge K'b/u$ for some $h/20\le b\le h$.
   By [accurate_of_tail](../../Bounds/BasinMeanWindow.lean),
   among $0\le y<M$ there are at most $(M+2^h)e^{-u/2}$ bad
   states for all sufficiently large $u$. This uses periodicity
   modulo $2^b$ and a union bound over the window. The
   [record transfer](../../Bounds/DensityTransfer.lean) controls
   any hit on a bad state at least $2^{h+1}$ via a marked prefix
   of length at most $\lfloor(s_*+1)\log N\rfloor$. Its polynomial
   overhead in $\log N$ is absorbed into $e^{u/4}$.
4. For an input without such a hit, set $p_\pm=\mu\pm K'/u$ and
   $C_\pm=s_*\pm B/u$. Choosing
   $B=((1+(s_*+1)\log 3)K'+1)/D(\mu)$ gives
   $1+p_+\le C_+ D(p_+)$ and $1+p_- - C_- D(p_-)\ge1/u$ for
   large $u$. The upper construction uses $h$ halvings to select
   a decreasing block and pays $O(h^2)$ for a quadratic finish.
   In the [lower crossing argument](../../Bounds/DensityCrossing.lean),
   any forbidden fast block is also bad, since
   $D(p_-)\ge(\log 2)/20$ forces $b\ge h/20$. This gives
   $$
     C_-(\log x-(h+1)\log 2)\le\tau(x)\le C_+\log x+O(h^2).
   $$
   See [both margins](../../Bounds/BasinBiasMargins.lean) and
   [limit_error](../../Bounds/BasinBiasError.lean).
   Both $h^2$ and $\log N/u$ are $O(u^{2j})$. Finally
   [rare_of_large](../../Bounds/DensityRare.lean) absorbs the
   discarded inputs $x<\sqrt N$ and lets us use $\log x$ in
   the error term.

The conditional concentration transfer from `BiasRate` to `restart_tail`
uses only the three standard axioms. The three unconditional results
above report those plus `Lean.ofReduceBool` and `Lean.trustCompiler`,
including the dependencies of the finite reachability certificates.
