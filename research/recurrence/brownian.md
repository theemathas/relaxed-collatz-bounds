# Brownian last-passage estimates and normalization

Let $B_1,\ldots,B_k$ be independent standard real Brownian motions, with variance $t$ at time $t$. For integral $k\ge1$ put
$$
 L_k=\max_{0=t_0\le t_1\le\cdots\le t_k=1}
      \sum_{i=1}^k (B_i(t_i)-B_i(t_{i-1})).
$$
The following standard bounds, with absolute implicit constant, are sufficient for the small-budget analysis.
$$
 2\sqrt k-O(k^{-1/6})\le\mathbb E L_k\le2\sqrt k,\qquad
 \mathbb E\exp(t(L_k-2\sqrt k))\le\exp(t^2/2)\quad (t\ge0).    \tag{1}
$$
In particular $\mathbb E L_k/\sqrt k\to2$, and
$\Pr(L_k\ge2\sqrt k+x)\le e^{-x^2/2}$ for $x\ge0$.
Changing the time horizon to $T>0$ multiplies the value in distribution by $\sqrt T$. Multiplying all Brownian motions by $1/2$ multiplies the value by $1/2$.

## The external identity

The value $L_k$ has the law of the largest eigenvalue of a $k\times k$ Hermitian Gaussian matrix $H$ with density proportional to $\exp(-\operatorname{tr}(H^2)/2)$. This is the marginal form of [Baryshnikov, *GUEs and queues*, Theorems 0.4 and 0.7](https://link.springer.com/content/pdf/10.1007/PL00008760.pdf). Continuity allows either strict internal times in the supremum or the closed simplex above. To specify the normalization unambiguously see [Doumerc, *An asymptotic link between LUE and GUE and its spectral interpretation*, equations (1) and (4)](https://arxiv.org/pdf/math/0204175).

In this normalization $H$ is a standard Gaussian vector for the real inner product $\operatorname{tr}(AB)$ on Hermitian matrices. The independent coordinates are the real diagonal entries and the real and imaginary parts above the diagonal, with variances 1 and $1/2$, respectively. This follows from the density, and avoids a discrepancy with the entrywise variance description just before the density in Baryshnikov's §0.6. Below we derive (1) to avoid requiring additional random matrix asymptotics. These are bounds on the external Brownian model, separate from any identification of a Collatz limit.

## Upper bounds

For a unit vector $v\in\mathbb C^k$ consider the centered Gaussian variables
$$
 X_v=v^*H v+Z,\qquad Y_v=\sqrt2\,\Re(g^*v),
$$
where $Z$ and the real and imaginary parts of all entries of $g$ are independent real standard normals, also independent of $H$. Each variable has variance 2, and
$$
 \mathbb E X_u X_v-\mathbb E Y_u Y_v
      =|u^*v|^2+1-2\Re(u^*v)=|1-u^*v|^2\ge0.
$$
It follows that for $t>0$,
$$
 \mathbb E e^{t\max_v X_v}\le\mathbb E e^{t\max_v Y_v}.
$$
Here is the comparison argument. Restrict to a finite set of vectors and use
$F(w)=(\sum_i e^{a w_i})^{t/a}$, $a>t$. Its mixed second derivatives for distinct indices are nonpositive. Along $w=\sqrt{1-s}X+\sqrt s Y$ for $0<s<1$, differentiation followed by one-dimensional Gaussian integration by parts in each independent normal gives
$$
 \frac{d}{ds}\mathbb E F(w)
   =\tfrac12\sum_{i,j}
      (\mathbb E Y_iY_j-\mathbb E X_iX_j)\,\mathbb E\partial_{ij} F(w)
   \ge0.
$$

The derivatives have at most exponential growth and the diagonal terms vanish by the variance identity. Take $a\to\infty$ by the elementary maximum bound on the exponential sum, then increase the finite sets to a countable dense subset and use continuity. Thus for $R=\|g\|$,
$$
           e^{t^2/2}\mathbb E e^{t L_k}\le\mathbb E e^{t\sqrt2 R}.
$$

To bound the right-hand side, tilt the law of $R$ by $e^{uR}$ for real $u$. The new density on $r>0$ is proportional to
$\exp(-V(r))$ with
$$
 V(r)=r^2/2-ur-(2k-1)\ln r,\qquad V''(r)\ge1.
$$
Since the density vanishes at both ends, integration by parts gives
$\mathbb E_u[(R-\mathbb E_u R)V'(R)]=1$. Subtract $V'(\mathbb E_u R)$ from $V'(R)$ inside this expectation to see that $\operatorname{Var}_u R\le1$. This variance is the second derivative of $\ln\mathbb E e^{uR}$. As $\mathbb E R\le\sqrt{2k}$ by the second moment, we get $\ln\mathbb E e^{t\sqrt2 R}\le2t\sqrt k+t^2$ for $t\ge0$, proving both upper bounds. The tail follows by exponential Markov with $t=x$.

## Lower bound for the mean

Tridiagonalize $H$ beginning at its first coordinate. Conditional on the column below the first diagonal entry, apply a unitary transformation on the remaining coordinates carrying that column to its length times the first basis vector there. The lower-right block was independent of this column and has unitary invariant density by the trace formula. Thus after rotation it is still independent with the same Gaussian law. Iterating on this block gives a real symmetric tridiagonal matrix with centered diagonal and nonnegative entries $b_j$ in positions $(j,j+1)$ and $(j+1,j)$.

Each $\sqrt2 b_j$ has the norm law above with $k-j$ in place of $k$. Hence $\mathbb E b_j^2=k-j$, $\operatorname{Var}(b_j)\le1/2$, so $\mathbb E b_j\ge\sqrt{k-j-1/2}$.

For large $k$ take $m=\lfloor k^{1/3}\rfloor$. Test the Rayleigh quotient on a unit vector proportional in the first $m$ positions to $\sin(\pi j/(m+1))$, $1\le j\le m$, and zero thereafter. For this vector $v$,
$\sum_{j<m}2v_jv_{j+1}=2\cos(\pi/(m+1))$ by the sine addition formula. All these products are nonnegative, so
$$
 \mathbb E L_k\ge 2\sqrt{k-m}\cos(\pi/(m+1))
              \ge 2\sqrt k-O(k^{-1/6}).
$$
This completes (1), with small $k$ absorbed by an absolute constant.
