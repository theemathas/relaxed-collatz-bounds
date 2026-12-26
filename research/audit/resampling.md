# Uniform tails for the cost of the exceptional suffix

## Statement and status

Use natural logarithms. One ordinary Collatz step is $x\mapsto x/2$ for even $x$, and $x\mapsto3x+1$ for odd $x$. Write this map as $C$. Put

$$
 c=\frac{3}{\log(4/3)},\qquad
 H(L)=cL+K\sqrt L\log(2+L)
$$

for an absolute constant $K$. For every $n$ let

$$
 M(n)=\min_{0\le j\le H(\log n)} C^j(n).
$$

**Theorem.** For some fixed $K$, every real $A>0$, all $N\ge1$ and all $Z\ge2$,

$$
 \#\{n\le N:M(n)>Z\}\ll_A N(\log Z)^{-A}.                  \tag{1}
$$

Consequently, for every $r>0$,

$$
 \sup_{N\ge1}\frac1N\sum_{n\le N}(1+\log M(n))^r<\infty.
$$

The latter follows by integrating (1) with $Z=e^t$ and $A>r$ for large $t$.

**Relaxed consequence.** Assume the uniform quadratic bound $\tau(x)\ll(1+\log x)^2$ from [the draft](../initial/Proof.md), §§1–3, under the dependencies [reviewed here](README.md). Follow the ordinary trajectory to the first occurrence of $M(n)$ within this budget, then take a shortest relaxed path to 1. The length $R(n)=\tau(M(n))$ of this terminal path satisfies

$$
 \sup_{N\ge1}\frac1N\sum_{n\le N} R(n)^r<\infty
 \qquad (r>0).                                               \tag{2}
$$

All exceptions occur in these last $R(n)$ steps. This proves the same moment bounds for the minimum number of exceptions, and controls the total cost of this **same** path by $H(\log n)+R(n)$. For example, outside $O_A(N/(\log N)^A)$ exceptions up to $N$, its total cost is at most $c\log n+O(\sqrt{\log n}\log(2+\log n))$ and all its exceptions lie within the last $\sqrt{\log n}$ steps. Indeed, discard $n<\sqrt N$ and apply (2) with $r>2A$. The lower bound for sparse exceptions in [density.md](density.md) explains the significance of $c$. A uniform worst-case estimate on $R(n)$ of logarithmic order remains open here.

The proof of (1) uses [Tao, arXiv:1909.03562v7](https://arxiv.org/pdf/1909.03562v7), §7, in particular Proposition 7.3. We give the deductions including the joint mixing estimate, so no unverified recent preprint is needed as a premise. We make no priority claim. Earlier results and limits of our source check appear below.

## 1. Joint ternary mixing

For positive odd $x$ let $T(x)=(3x+1)/2^{a(x)}$, where $a(x)=v_2(3x+1)$. Write $B_j(x)=\sum_{i=0}^{j-1}a(T^i x)$, so the physical clock of $T^j x$ is $j+B_j(x)$.

Use a separate probability space with independent variables $A_j$ satisfying $\Pr(A_j=a)=2^{-a}$ for integers $a\ge1$. Set

$$
 S_j=\sum_{i=1}^j A_i,\qquad V_j=\sum_{i=1}^j3^{i-1}2^{-S_i},
 \qquad P_j(b,v)=\Pr(S_j=b,\ V_j\equiv v\bmod 3^j).
$$

The dyadic rationals have a canonical reduction modulo $3^j$. Denote by $\Pi_m$ the operator on measures on $\mathbb Z\times(\mathbb Z/3^j)$ that averages the ternary coordinate over its cosets modulo $3^m$, keeping the first coordinate. The norm below sums absolute masses.

**Lemma 1.** For $1\le m\le n$,

$$
 \|P_n-\Pi_m P_n\|_1\ll_A m^{-A}.                            \tag{3}
$$

This joint form of earlier sum-conditioned estimates appears in [rStation 5](https://rstation.ai/problems/collatz/papers/5) and [rStation 6](https://rstation.ai/problems/collatz/papers/6). Here are details, using a slightly different stopping rule.

For a character $\chi$ of conductor $3^r$ and any complex-valued $w$ bounded by 1,

$$
 |\mathbb E[w(S_r)\chi(V_r)]|\ll_D r^{-D}                     \tag{4}
$$

for every $D>0$. Indeed, condition on the pair sums $D_i=A_{2i-1}+A_{2i}$ and on the leftover $A_r$ if $r$ is odd. These determine $w(S_r)$. The choices within pairs are conditionally independent, and the contribution from pair $i$ to $V_r$ is

$$
 3^{2i-2}2^{-(D_1+\cdots+D_i)}(2^{A_{2i}}+3).
$$

The singleton contributes only a phase. After taking absolute values the majorant is exactly the expectation on the right of Tao (7.5), with unmodified independent pair sums. For $D_i=3$ the two possible exponents are equiprobable. Tao's Lemma 7.2 bounds this pair factor by $\exp(-\varepsilon^3)$ on the white set (7.8)–(7.9), while every factor has modulus at most 1. Tao's Proposition 7.3 gives (4) for the resulting nonnegative majorant. The same bound holds with $S_q,V_q$ in place of $S_r,V_r$ for $q\ge r$, because the terms of $V_q$ past $r$ vanish modulo $3^r$ and the extra sum merely averages the weight.

First take $m\ge0.9n$. Fix a large $D>A+2$ and put $\alpha=\log_2 3$. For large $n$ stop at the first $k$ such that

$$
 S_k\ge\alpha n-C_0\log n.
$$

Discard words for which $k>0.85 n$, or for which the prefix through $k$ violates either of

$$
 \max_{i\le k} A_i\le C_1\log n,\qquad
 S_i\ge1.8i-C_1\log n\quad(1\le i\le k).
$$

Choose $C_1$ large in terms of $D$, then $C_0>2C_1+1$. Discarded mass is $O_D(n^{-D})$. The first failure has exponentially small probability since $2\cdot0.85>\alpha$ and the variables have exponential moments about 0. The maximum bound follows by a union bound. For the last condition use $\mathbb E e^{t(1.8-A_1)}<1$ for small fixed $t>0$ and sum the exponential Markov bounds over $i$.

For fixed surviving $k,l=S_k$ consider the subprobability $\nu_{k,l}$ of the prefix value $V_k\bmod 3^n$, weighted by the original prefix probabilities. We have $V_k\ll 2^{C_1\log n}$ as a real number by $1.8>\alpha$, and $l\le\alpha n-(C_0-C_1)\log n$. Hence the positive integer $2^l V_k$ is smaller than $3^n$. Its residue determines it and hence the word at fixed $k,l$. For $k\ge2$, subtract $3^{k-1}$ and take the 2-adic valuation to recover $A_k$, since $2^{S_{k-1}}V_{k-1}$ is odd. Divide by $2^{A_k}$ and iterate. The sum $l$ recovers $A_1$. Thus every atom of $\nu_{k,l}$ has mass at most $2^{-l}$, giving

$$
 3^n\|\nu_{k,l}\|_2^2\le 3^n2^{-l}\le 2^{C_0\log n}.
$$

At a fixed total $b$, the contribution to $P_n(b,\cdot)$ from these prefixes is a convolution of $\nu_{k,l}$ with the law of $3^k2^{-l}V_{n-k}$ restricted to $S_{n-k}=b-l$ on an independent tail. All the survival conditions above are prefix measurable. For a Fourier frequency killed by $\Pi_m$, its conductor $3^u$ satisfies $u>m$. The tail factor is $O_{D'}(n^{-D'})$ by (4) with the exact-sum indicator, since $u-k\ge0.05n$. By Parseval and Cauchy–Schwarz the $\ell^1$ norm of the convolution after $I-\Pi_m$ is bounded by

$$
 O_{D'}(n^{-D'})\sqrt{3^n\|\nu_{k,l}\|_2^2}.
$$

Here Fourier coefficients sum the masses against the characters without a normalizing factor. Sum over $k,l,b$ with $b\le3n$ and take $D'$ sufficiently large. Larger totals have exponentially small probability, and the discarded mass costs at most twice its size in (3). This proves the near-scale case.

For $m\le j\le n$, reducing the second coordinate of $P_n$ modulo $3^j$ gives $P_j$ convolved in the first coordinate with the independent extra sum of length $n-j$. Uniformly extending residues back to modulus $3^n$ preserves the norm. Hence

$$
 \|\Pi_j P_n-\Pi_i P_n\|_1\le\|P_j-\Pi_i P_j\|_1
 \qquad (m\le i\le j).
$$

Telescope from $n$ down to $m$ by factors near $0.9$, using $i=\max(m,\lceil 0.9j\rceil)$ while $j\ge20$ and $j>m$. The errors form a geometric sum $O_A(m^{-A})$. Bounded $m$ can use the trivial bound 2. This proves Lemma 1.

## 2. An integer lift on one dyadic interval

Let $\mathcal U_X$ mean the uniform distribution on the odd integers of $[X,2X)$, for real $X\ge2$, and $\mathcal D_{j,X}$ the law of $(B_j(x),T^j x)$ when $x\sim\mathcal U_X$. Define for odd positive $y$

$$
 \bigl[\mathcal L_{j,X}P\bigr] (b,y)=
 \frac{2^{b+1}}{X}\,
 {\bf1}_{X\le 2^b y/3^j<2X}\,
 P(b,y\bmod 3^j).
$$

We only use nonnegative integer $b$. On $b\le Q$, each column has $\ell^1$ norm $1+O(2^Q/X)$, since a given residue among odd $y$ repeats every $2\cdot3^j$ and the window has length $3^j X/2^b$.

**Lemma 2.** Uniformly in integer $j\ge1$ and integer $Q\ge0$ with $2^Q\le X$,

$$
 \|{\bf1}_{b\le Q}(\mathcal D_{j,X}-\mathcal L_{j,X}P_j)\|_1
 \ll 2^Q/X.                                                  \tag{5}
$$

For a positive exponent word $a_1,\ldots,a_j$ of total $b$ define

$$
 F_j=\sum_{i=1}^j 3^{j-i}2^{-(a_i+\cdots+a_j)}.
$$

Reversal of an iid word shows $(b,F_j\bmod3^j)$ has law $P_j$. A true orbit with this word satisfies $y=3^j2^{-b}x+F_j$. Conversely, if odd $y\ge1$ has residue $F_j\bmod 3^j$, the backward operation $y\mapsto(2^{a_j}y-1)/3$ yields an odd positive integer with residue $F_{j-1}\bmod3^{j-1}$. This follows by $2^{a_j}F_j=3F_{j-1}+1$, taking $F_0=0$. Induction recovers the entire path, and oddness at each stage ensures the valuations are exact.

Thus we count an arithmetic progression of odd $y$ with the residue constraint for each word. The true starting point satisfies

$$
 x=x_0-\sum_{i=1}^j2^{a_1+\cdots+a_{i-1}}/3^i,\qquad
 x_0=2^b y/3^j .
$$

The shift is bounded by $2^b/2$ and the spacing of $x_0$ is $2^{b+1}$. Replacing the window condition on $x$ by that on $x_0$ changes $O(1)$ terms per word. Each true term has weight $2/X+O(X^{-2})$. Replacing all true weights by $2/X$ costs $O(1/X)$ in total. The number of words with $b\le Q$ is at most $2^Q$, since each has iid probability $2^{-b}\ge 2^{-Q}$. Summing the errors gives (5), with $2^{b+1}/X$ in the lift precisely canceling the iid probability apart from the common $2/X$.

## 3. Replacing a short prefix by a random change of scale

For every $X\ge2$ define $h(X)=2\lfloor0.015\log X\rfloor$. Take $L=\log X$ large, $d=m=\lfloor0.015L\rfloor$, $h=h(X)=d+m$, $Q=\lfloor0.2L\rfloor$. For an integer $s$ put $X_s=3^d X/2^s$. Use only

$$
 G_X=\{s\ge d: |s-2d|\le\sqrt d\log d\}.
$$

Let $\sigma_s$ translate the first coordinate of a pair by $s$.

**Lemma 3.** For every $A>0$,

$$
 \left\|\mathcal D_{h,X}-
    \sum_{s\in G_X}\Pr(S_d=s)\,\sigma_s\mathcal D_{m,X_s}
 \right\|_1\ll_A L^{-A}.                                    \tag{6}
$$

The sum is a subprobability. Its summands use a fresh uniform odd integer at the indicated scale, without a claim of independence between consecutive segments of an actual trajectory.

To prove this, first restrict to $b\le Q$. Lemma 2 allows replacement of $\mathcal D_{h,X}$ by $\mathcal L_{h,X}P_h$. Lemma 1 and the column bound then allow $P_h$ to be replaced by

$$
 \bigl[\Pi_m P_h\bigr] (b,v)=3^{-d}\sum_{s\le b}\Pr(S_d=s)\,
                            P_m(b-s,v\bmod3^m).
$$

Indeed, $V_h\bmod3^m$ depends only on the first $m$ of the iid variables. The multiplier $3^{-d}$ in this identity changes $2^{b+1}/X$ into $2^{b-s+1}/X_s$, and the window becomes $X_s\le 2^{b-s} y/3^m<2X_s$. Therefore the image under the lift is exactly

$$
 \sum_{s\le Q}\Pr(S_d=s)\,\sigma_s\mathcal L_{m,X_s}P_m
 \quad\text{restricted to } b\le Q.
$$

Here $X_s\ge X2^{-Q}$, and the error from (5) with cutoff $Q-s$ is $O(2^{Q-s}/X_s)\le O(2^Q/X)$ in each summand before weighting. Restricting $s$ to $G_X\subset[0,Q]$ costs $O_A(L^{-A})$ by the exponential Markov inequality. In detail, $\log\mathbb E e^{t(A_1-2)}=O(t^2)$ near zero, so a deviation $\sqrt d\log d$ costs $O(\exp(-c_0(\log d)^2))$ for some $c_0>0$.

Finally, $\Pr(S_h>Q)$ is exponentially small in $L$ by $2h\le0.06 L$ and the same moment bound with a fixed small positive parameter. The original lift on $b\le Q$ thus has mass $1+O_A(L^{-A})$ by its column sums. Both sides of (6) have at most unit mass, so the established restricted comparison handles the omitted tails too. This proves the lemma.

## 4. Keeping the physical clock and iterating

For $s\in G_X$ write $L_s=\log X_s$. For all sufficiently large $L$,

$$
 0.9 L\le L_s\le0.999 L,\qquad h(X_s)\ge m,\qquad
 d+s\le H(L)-H(L_s).                                        \tag{7}
$$

Indeed, $L-L_s=d\log(4/3)+(s-2d)\log 2$, so its ratio to $L$ tends uniformly to $0.015\log(4/3)$. Also

$$
 (d+s)-c(L-L_s)=(1-c\log2)(s-2d)=O(\sqrt L\log L).
$$

The correction in $H$ absorbs this error for a single sufficiently large $K$, using $L_s\le0.999L$.

At each dyadic scale define $p(X,Z)$ to be the probability under $\mathcal U_X$ that there is **no** Syracuse index $j\ge h(X)$ satisfying both

$$
 T^j x\le Z,\qquad j+B_j(x)\le H(\log X).
$$

The lower cutoff $h(X)$ is important because a visit before the coupled state on the replacement orbit may have no counterpart on the original orbit.

This event is a bounded test of the pair $(B_h(x),T^h x)$. Under the replacement pair $(s+B_m(x'),T^m x')$, $x'\sim\mathcal U_{X_s}$, any witness for success at scale $X_s$ has $j\ge h(X_s)\ge m$. Its occurrence after $j-m$ further Syracuse steps costs a total of

$$
 h+s+B_m(x')+(j-m)+B_j(x')-B_m(x')
 =d+s+j+B_j(x')\le H(L).
$$

Consequently (6) yields

$$
 p(X,Z)\le\sum_{s\in G_X}\Pr(S_d=s)p(X_s,Z)+O_A(L^{-A}).      \tag{8}
$$

Take $Z$ sufficiently large. Stop the iteration as soon as $2\le X\le\sqrt Z$. Then $p(X,Z)=0$. Indeed, $T(x)\le2x$ gives $T^h x\le2^h\,2X\le Z$ for these scales, and $2^{B_h(x)}T^h x\le4^h x$ by multiplying the true recurrence. Thus

$$
 h+B_h(x)\le3h+\log_2 x\le H(\log X).
$$

All earlier scales admit (7) and (8), with successor scales at least 2. The errors along every branch of (8) sum to $O_A((\log Z)^{-A})$ because consecutive active logarithms decrease by a factor at most $0.999$ and each is above $\tfrac12\log Z$. The nonnegative branch weights sum to at most 1 at each split. Equivalently, one can replace the weighted sum by the maximum over successors at each scale. This proves the same upper bound for $p(X,Z)$ uniformly in $X\ge2$.

Since $H$ is increasing, (1) follows for odd integers by covering $[2,N]$ by dyadic intervals with total length $O(N)$. The start 1 causes no problem. For $n=2^i x$ with $x$ odd, initial ordinary halvings cost $i\le c i\log2$, so $i+H(\log x)\le H(\log n)$. Sum the odd bound for $x\le N/2^i$ over $i$. Bounded $Z$ is covered by increasing the implied constant. This completes the proof.

## Related work and limits of the source check

* [Tao](https://arxiv.org/abs/1909.03562v7) proved almost bounded values in logarithmic density. The joint mixing ingredient here implements the direction in his Remark 1.16, with the essential analytic estimate imported from §7.
* [Allikvere](https://doi.org/10.5281/zenodo.21499244) is credited with the earlier natural-density theorem and sum-conditioned mixing by [the joint mixing note](https://rstation.ai/problems/collatz/papers/5) and [the renewal comparison](https://rstation.ai/problems/collatz/papers/6). Those two rStation papers describe retaining the clock in the pairing argument. The latter also explains the distinction between an exact real lift and a first-passage comparison.
* Relevant prior work by Leen includes [A Gaussian law for Collatz total stopping times](https://doi.org/10.5281/zenodo.23046896) and [Brownian motion in Collatz orbits](https://doi.org/10.5281/zenodo.23252395). [This discussion](https://rstation.ai/r/collatz/posts/124) and [the first-landing paper](https://rstation.ai/problems/collatz/papers/12) specifically attribute an arbitrary inverse-logarithmic-power minimum tail to Leen. We could not directly retrieve the Zenodo manuscripts here. We have not independently established the exact hypotheses, clock, or finite-sample uniformity of their strongest conclusions.
* The argument to compare against earlier proofs is (6)–(8). It keeps the random dilation resulting from $s$ and counts only visits after an overlapping segment, avoiding estimates for a real first-passage distribution. Tao's renewal estimate in the proof of (4) remains essential. We did not locate this precise comparison in the accessible sources. That search does not establish novelty, even for the method.
