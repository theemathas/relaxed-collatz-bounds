# Smaller integer coefficients by counting common divisors

This strengthens [the interpolation estimate](ladder.md). For the
same path input, with $L=\log_2 n$ sufficiently large,
$$
  \boxed{\displaystyle
   \tau(n)=O\!\left(L^2\,\frac{\ln\ln L}{\ln L}\right).} \tag{1}
$$
Here $\ln$ denotes the natural logarithm. The improvement comes
entirely from choosing the polynomial in Section 3 of that note.
We keep its proof as a simpler version. The estimates here are
elementary, outside Lean, and still do not give a fixed power saving
in $L$.

## 1. Integer binomial moments on an arbitrary dense set

Let $m$ be a sufficiently large integer and put
$$
 N=4m,\qquad e=\lceil m/\ln m\rceil,\qquad d=m+e .
$$
Take **any** $d$ distinct integers $0\le u_1<\dots<u_d\le N$.
There exist integers $p_i$, not all zero, satisfying
$$
 \sum_{i=1}^d p_i\binom{u_i}{j}=0\quad(0\le j<m),
 \qquad
 \max_i |p_i|\le \exp(O(m\ln\ln m)). \tag{2}
$$

### Reduction to a least common multiple

Let $A$ be the $m\times d$ matrix in (2), with $j$ indexing the rows.
Its maximal minors have absolute values
$$
 \frac{\prod_{i<j,\ i,j\in I}(u_j-u_i)}{\prod_{j=0}^{m-1}j!},
 \qquad |I|=m,
$$
by the Vandermonde determinant and the leading coefficients of the
binomial polynomials. In particular it has full row rank. Write
$\Delta$ for the maximum absolute value and $g$ for the gcd of
these minors.

We recall the short lattice argument to indicate exactly which
height is needed. Choose $m$ columns forming a matrix $C$ with
$|\det C|=\Delta$. Then $C^{-1}A$ has entries of absolute value
at most 1 by Cramer's rule. The vectors $C^{-1}Az$ for integral
$z\in[0,H]^d$ lie in $[-dH,dH]^m$ and occupy at most $\Delta/g$
cosets of $\mathbb Z^m$. Indeed the number of cosets is bounded by
the index of $C\mathbb Z^m$ in the full rank subgroup $A\mathbb Z^d$
of $\mathbb Z^m$. If $B$ is an integer basis matrix for that subgroup
the index is $\Delta/|\det B|$. Each column of $B$ is an integer
combination of columns of $A$, so $\det B$ is divisible by $g$ by
multilinearity. The elementary subgroup facts here follow as well
by taking a triangular basis using successive least positive
coordinates, and counting residues along its diagonal.

There are at most $(2dH+1)^m\Delta/g$ distinct vectors.
Two equal images give (2) by subtraction if $(1+H)^d$ exceeds that
number. Thus it suffices to prove
$$
             \ln(\Delta/g)=O(eN\ln\ln N), \tag{3}
$$
since $m\ln(3d)=O(eN)$ and we can take
$H=\lceil\exp(C_0 N\ln\ln N)\rceil$ for a large absolute $C_0$.

For $T\subset\{1,\ldots,d\}$ of cardinality $e$, let
$$
 D_T=\prod_{\substack{1\le i<j\le d\\i\in T\ \mathrm{or}\ j\in T}}
 (u_j-u_i).
$$
The minor omitting $T$ equals a common rational factor times $1/D_T$,
so
$$
               \Delta/g=\frac{\operatorname{lcm}_T D_T}{\min_T D_T}.
$$
For example, this follows by taking each prime valuation.
If $d_i=\prod_{j\ne i}|u_j-u_i|$, then
$d_i\ge(i-1)!(d-i)!\ge(d-1)!/2^{d-1}$. Every difference is at most
$N$. Consequently
$$
 \ln D_T
 =\ln\frac{\prod_{i\in T} d_i}{\prod_{i<j,\ i,j\in T}(u_j-u_i)}
 \ \ge\ e d\ln N-O(eN).
 \tag{4}
$$
Here $(d-1)!\ge((d-1)/\exp(1))^{d-1}$ follows by integration,
$d\asymp N$, and $e\ln N=O(N)$.

### The prime contributions

For a positive integer $q$, put
$n_{q,a}=\#\{i:u_i\equiv a\bmod q\}$ and write $n_{q,u_i}$
with the second subscript reduced modulo $q$. For a prime $p$,
$$
 v_p(d_i)=\sum_{k\ge1}(n_{p^k,u_i}-1).
$$
Each summand is at most $N/p^k$. The contribution of $k\ge2$ to
$\ln\operatorname{lcm}_T D_T$ is therefore at most
$e N\sum_p(\ln p)/(p(p-1))=O(eN)$, since $D_T$ divides
$\prod_{i\in T} d_i$.

For $k=1$ we will bound
$$
 \sum_{p\le N}\ln p\ \max_{|T|=e}\sum_{i\in T} n_{p,u_i}
 \le e d\ln N+O(e N\ln\ln N). \tag{5}
$$
The contribution of replacing $n_{p,u_i}$ by $d/p$ is at most
$e d(\ln N+O(1))$. Indeed $\sum_{p\le N} \ln p=O(N)$ follows by
applying the central binomial coefficient bound to dyadic ranges,
and
$$
 N\sum_{p\le N}\frac{\ln p}{p}
 \le\sum_{p\le N}\lfloor N/p\rfloor\ln p+\sum_{p\le N}\ln p
 \le\ln(N!)+O(N).
$$

For the deviations write
$$
 V_p=\sum_{a\bmod p}(n_{p,a}-d/p)^2 .
$$
We need the following elementary case of the large sieve,
$$
 \sum_{P<p\le 2P}p V_p\ll (P^2+N)d. \tag{6}
$$
For completeness let $S(\theta)=\sum_i\exp(2\pi\mathrm{i}u_i\theta)$.
Finite Fourier orthogonality gives
$p V_p=\sum_{j=1}^{p-1}|S(j/p)|^2$. All these points for primes in
the indicated range are distinct and separated on the circle by at
least $1/(4P^2)$. Center disjoint intervals of this length at them
(up to endpoints). At the center, $|S|^2$ is at most its interval
average plus the integral there of $2|S S'|$ by the fundamental
theorem of calculus. Sum, then use Cauchy–Schwarz and
$\|S\|_2^2=d$, $\|S'\|_2\le 2\pi N\sqrt d$ on the unit circle.
This gives (6).

For **every** choice of $T$ we have
$$
 \sum_{i\in T}(n_{p,u_i}-d/p)
 \le \left(e\sum_{a\bmod p}n_{p,a}(n_{p,a}-d/p)^2\right)^{1/2}
 \le \sqrt{2eN V_p/p},\qquad p\le N .
$$
It matters that we can average over $e$ omissions even though the
maximizing set of omissions may depend on the prime. Using
Cauchy–Schwarz again, the contribution of the deviations in a dyadic
range $P<p\le2P$, $p\le N$, is at most
$$
 \begin{aligned}
 &\sqrt{2eN}
 \left(\sum_{P<p\le2P}p V_p\right)^{1/2}
 \left(\sum_{P<p\le2P}\frac{\ln^2 p}{p^2}\right)^{1/2}\\
 &\hspace{8mm}\ll eN\sqrt{\frac{N}{e}\ln(2P)
          \left(\frac1P+\frac P N\right)}.
 \end{aligned}
$$
In the last estimate use (6), $d\le N$, and the dyadic prime bound
above. For $(\ln N)^4\le P\le N/(\ln N)^4$, this is
$O(eN/\ln N)$ since $N/e=O(\ln N)$. The $O(\ln N)$ such ranges cost
$O(eN)$. For the remaining $O(\ln\ln N)$ dyadic ranges, the trivial
bound $n_{p,u_i}\le2N/p$ costs $O(eN)$ per range. This proves (5).
Together with (4) and the higher prime powers this gives (3) and
proves (2).

## 2. Inserting the new coefficients

Use the [interpolation argument](ladder.md) with the following
modifications. Its Sections 1 and 2 are unchanged. In Section 3 take
$$
 h=\ln(1/\epsilon),\quad
 \tfrac15\ln X\le h\le 10 X^{1/4},\quad
 m=\left\lceil\frac{8X}{h}\right\rceil,\quad
 e=\lceil m/\ln m\rceil,\quad N=4m,\qquad
 K=\left\lceil C_1 X\frac{\ln\ln X}{\ln X}\right\rceil.
$$
For any $m+e$ good positions use (2) above in place of the elementary
pigeonhole choice there. The near-multiple error in that proof is
$$
 E=(m+e)\max_i|p_i|\,2^{N+X^{3/4}},\qquad
 \ln E=O(X\ln\ln X/\ln X).
$$
We have $m\gg X^{3/4}$, $\ln m\asymp\ln X$ and $mh=O(X)$.
In particular $N+e\ln(N/\epsilon)=O(X/\ln X)$. These estimates are
independent of $C_1$. The first $e$ moments are small by
$(m-e)h\ge4X$ exactly as before. Each subsequent moment is controlled
by [inequality (3) there](ladder.md#2-a-bound-for-successive-binomial-moments),
as its growth factor times $E$ is below $2^{K-1}$ for a large enough
$C_1$. The same interpolation contradiction follows.

In Section 4 of that proof $vN=O(X^{5/4})=o(MK)$, and
$N\epsilon+M=o(K)$ still holds. Thus its sparse arithmetic estimate
with the hypotheses of (5) there becomes
$$
                   B=O(M X\ln\ln X/\ln X).
$$
Section 5 then gives (1), since $L^{4/5}=o(L\ln\ln L/\ln L)$ and
$X$ between $L^{4/5}$ and $L+O(1)$ implies $\ln X\asymp \ln L$.
