# Distinct roots in a small disk

The formal theorems are
[Bounds.Entropy.cluster and cluster_pow](../../Bounds/EntropyCluster.lean).
For a nonzero integer polynomial $B$ of degree at most $m$ with
coefficients of absolute value at most $2^G$, let $w$ distinct
complex roots lie in $|x-z|\le2^{-h}$, $z\in\mathbb Q$. Then
$$
                       h w(w-1)\le 10m(G+m).
$$
Consequently for any nonzero integer polynomial $A$, any natural
$k$, and $ht^2>10m(G+m)$, the number of distinct roots of $A^kB$
in this disk is at most $\deg A+t$. In Lean the latter theorem
translates the polynomial by $z$ and counts roots near zero.

Here is a way to handle repetitions without factoring out a radical.
Write $b$ for the leading coefficient, $n=\deg B$ and $\mathcal R$
for the multiset of complex roots. Consider the resultant
$$
 \operatorname{Res}_X(B(X),B(X+Y))
  = b^{2n}\prod_{\alpha,\beta\in\mathcal R}(Y+\alpha-\beta).
$$
It is an integral polynomial in $Y$. The coefficient of its
lowest nonzero power of $Y$ is a nonzero integer. Thus
$$
    1\le |b|^{2n}\prod_{\alpha,\beta\in\mathcal R}\delta(\alpha,\beta),
    \qquad
    \delta(\alpha,\beta)=
    \begin{cases}
       1 & \alpha=\beta,\\
       |\alpha-\beta| & \alpha\ne\beta.
    \end{cases}
$$
This is [resultant_lower](../../Bounds/EntropyClusterResultant.lean).
Each pair costs at most
$2\max(1,|\alpha|)\max(1,|\beta|)$, with a factor $2^{-h}$ saved for
each of the $w(w-1)$ ordered distinct pairs in the disk. Therefore
$$
       2^{h w(w-1)}\le 2^{n^2}\mathcal M(B)^{2n}
             \le 2^{n^2+2n(m+1+G)},
$$
using the coefficient sum bound on Mahler measure. This gives
the displayed claim. All three declarations use only propext,
Classical.choice and Quot.sound.

## Limitation for the high-power construction

The [auxiliary polynomial construction](../../Bounds/LadderCluster.lean)
can make a power times a multiplier vanish at prescribed coefficient
positions. Consider the proposed regime $D=L/G$, a power $k$, a
multiplier of degree $m$ of order $Kk$ (with $K$ growing slowly),
and disks with $h$ of order $L/k$. The bound above gives a term of
order $k\sqrt{K/D}$ when $m\le G$. A target of order $k/D$ for that
term would need a further factor of order $\sqrt{KD}$. One might
choose among the many possible multipliers to avoid a large cluster
instead of estimating the worst case over all polynomials of the
same height and degree. No argument here proves such a choice.
