# A polynomial rigidity problem on dense integer sets

Here is a **conditional reduction** to a question about a real polynomial
taking values very close to integers. Unlike the [rank test](ranks.md)
this question need not mention the two primes, exponential samples,
or linear forms in logarithms. I have no proof of the needed rigidity.
Some stronger formulations are **false**, as shown in Section 4.

## 1. A sufficient condition

Consider sequences $N\to\infty$ and $U\subseteq\{0,\ldots,N\}$
with $|U|=(1-o(1))N$, whose complements are unions of at most
$N^{2/3}$ intervals. Suppose a real polynomial $P$ of degree at most
$m_0=\lfloor100N^{32/33}/\ln N\rfloor$ and integers $W_i$ satisfy
$$
         |P(i)-W_i|\le\exp(-N^{21/22}/10)\qquad(i\in U).
$$

Can we always find, for large $N$,

* an interval $I\subseteq[0,N]$ of length $A\ge N^{0.98}$
  with $|U\cap I|=(1-o(1))A$,
* a polynomial $Q$ of degree $d\le m_0$ and a positive integer $H$
  with $\ln H\le \tfrac12 d\ln(A/d)$, such that
  $H Q(i)\in\mathbb Z$ and $|Q(i)-W_i|\le1$ for $i\in U\cap I$?

Allow constant polynomials including zero with $d=0$, $H=1$.
**Conditional theorem.** An affirmative answer implies
$\tau(n)=O((\log n)^{2-1/64})$.
We do not assume that a general rigidity statement is true.
The reduction gives structural requirements on the arithmetic
samples needed for a counterexample to this power saving.

## 2. An obstruction by divided differences

Let $X\to\infty$, $N=\lfloor X^{33/32}\rfloor$ and $U$ be dense
as in Section 1. Suppose
$$
  f(u)=T\exp(\epsilon u),\quad 2^{X/2}\le T\le2^{2X},\qquad
  \tfrac15\ln X\le h=\ln(1/\epsilon)\le 10 X^{1/4}.
$$
Suppose $W_i$ are integers with $|W_i-f(i)|\le1$ on $U$.
Then no $I,Q,H$ satisfy the proposed conclusion of Section 1.

Indeed suppose there are such $I,Q,H$. Since $T$ is large,
$Q$ is nonzero, with leading
coefficient $a_d\ne0$. For each $1\le k\le d+1$ use $k+1$ points
$u_0<\cdots<u_k$ in $U\cap I$ separated by at least $A/(4k)$, possible
by taking points of ranks $1+j\lfloor (|U\cap I|-1)/k\rfloor$ for
$0\le j\le k$. Use the divided difference multiplied by $k!$,
$$
                 L_k(g)=k!\sum_{i=0}^k
                   \frac{g(u_i)}{\prod_{j\ne i}(u_i-u_j)} .
$$
This is the $k$th derivative somewhere between the extreme nodes
for smooth $g$. Subtract the degree $\le k$ Lagrange interpolant
and apply Rolle's theorem $k$ times. The sum of absolute weights
is at most
$$
      k!\left(\frac{4k}A\right)^k
          \sum_{i=0}^k\frac1{i!(k-i)!}
          =\left(\frac{8k}A\right)^k .
$$
For $k=d+1$ we have $L_k(Q)=0$, and $|Q-f|\le2$ at the selected nodes, hence
$$
         T e^{-kh}\le2(8k/A)^k,\qquad
         kh\ge \ln(T/2)+k\ln(A/(8k)).                            \tag{1}
$$
In particular $d\gg X/h\gg X^{3/4}$, so
$h=o(d)$ and $N\epsilon=o(d)$, the latter since
$X^{1/32} h e^{-h}=o(1)$ uniformly.

For $k=d$ we get instead
$$
       |d!a_d|\le T e^{N\epsilon-dh}+2(8d/A)^d.                 \tag{2}
$$
There is also a lower bound using much closer nodes. Some interval
of integer length $w=(1+o(1))d$ contains at least $d+1$ points
of $U\cap I$. To see this, write $\rho$ for the fraction missing inside $I$ and
partition the range into blocks of
$\lceil(1+3\sqrt{\rho})d\rceil+1$ consecutive integers, ignoring
the final incomplete block. Since $d=o(A)$ some whole block
misses at most a $2\rho$ fraction. This suffices for large $N$.

Interpolate at $d+1$ of these close points. For a node of offset
$j$ from the left endpoint, the product of its differences from
all the others divides $j!(w-j)!$, hence divides $w!$. By
integrality of the $H Q(i)$ the Lagrange formula gives
$H w! a_d\in\mathbb Z\setminus\{0\}$. Therefore
$$
                |d!a_d|\ge d!/(H w!)\ge e^{-\ln H-o(d\ln X)} .
$$
Write $R=d\ln(A/d)$. This is $\gg d\ln X$ since
$A\ge N^{0.98}$ and $d=O(X/\ln X)$.
The second term of (2) is $e^{-R+O(d)}$, while $\ln H\le R/2$.
The first term must therefore give
$dh\le\ln T+R/2+o(R)$. This contradicts (1), since
$h=o(d)$ and $(d+1)\ln(A/(8(d+1)))=R+O(d+\ln N)$.
In fact the argument excludes every $\ln H\le(1-c)R$ with fixed
$c>0$.

## 3. Sparse blocks give approximate low-degree fits

Use [the sparse arithmetic problem (5)](ladder.md#4-a-sparse-arithmetic-bound)
with $X=\log_2 x$, $X^{1/3}\le M\le X^{2/3}$, and let
$G=\lceil X^{63/64}\rceil$. Suppose on some sequence
$X\to\infty$ we have $B/(M G)\to\infty$.
As there choose $1\le t\le X^{1/4}$ and $v\ge1$ integral with
$\epsilon=|t\ln3-v\ln2|\le 2X^{-1/4}$. The elementary bounds on
$h=\ln(1/\epsilon)$ in Section 2 hold. Put $N=\lfloor X^{33/32}\rfloor$.
Since $vN\ll X^{41/32}=o(MG)$, average over integer
$b_0\in[0,B-G-vN]$. We can ensure that at $(1-o(1))N$ of
the positions
$$
        b=b_0+vi,\qquad 0\le i\le N,
$$
all term exponents $b_j$ are at distance greater than $2G$ from $b$.
Indeed only $O(MG)$ values of $b$ violate the condition.
These good indices form $U$. The holes are a union of at most $M\le N^{2/3}$
intervals each of at most $1+4G/v$ positions before merging.

With $\alpha=\log_2 3$ and $a=\lceil b_0/\alpha\rceil+ti$ put
$$
              W_i=\frac{3^a}{2^{b+G}}
                    \left(x+\sum_{b_j<b} c_j2^{b_j}/3^{a_j}\right)
                      \qquad(i\in U).
$$
These are integers. The earlier denominators clear since
$|\alpha a-b|=O(1+N\epsilon)$ and $M+N\epsilon=o(G)$.
All later terms disappear modulo $2^{b+G}$. Also
$$
               \left|W_i-\frac{x3^a}{2^{b+G}}\right|
                     \le 2^{-G+O(M+N\epsilon)}\le2^{-G/2}.
$$
Reverse the progression and indices if necessary to obtain the
function $f$ of Section 2 from $x3^a/2^{b+G}$. It has
$\log_2 T=X-G+O(1+N\epsilon)$.
Take $m=\lceil60X/\ln X\rceil$ and approximate $f$ by its
Taylor polynomial of degree $m-1$ at zero. The error is at most
$$
      T e^{N\epsilon}\left(\frac{\exp(1)N\epsilon}{m}\right)^m
        \le e^{-X}.
$$
Indeed $\ln(m/(\exp(1)N\epsilon))\ge(\ln X)/8$ for all large
$X$ by $h\ge(\ln X)/5$. Also $G\ge N^{21/22}$, so the
Taylor polynomial and $W_i$ satisfy the hypothesis of the open
implication, while Section 2 disproves its conclusion for them.
Thus that implication would prove $B=O(MX^{63/64})$.
The [block argument](ladder.md#5-application-to-total-path-length)
gives the stated conditional theorem since $4/5<63/64$.

## 4. Why allow denominators and a subinterval?

Requiring a fit with **exact integer values** fails even on the
full interval. Take $m=m_0$ and
$$
      P(i)=2^{-m-1}\sum_{j=0}^m(-2)^j\binom{i}{j},
                 \qquad W_i=P(i)-2^{-m-1}(-1)^i .
$$
The binomial theorem shows $W_i$ is integral for $i\ge0$, and
$2^{-m-1}$ is below the allowed error for large $N$. But on
$m+2$ consecutive points $W_i$ cannot agree with a polynomial of
degree at most $m$. Its difference of order $m+1$ is nonzero.
The denominator $H=2^{m+1}$ does satisfy the allowance in Section 1
for $Q=P$ on the full interval.

Likewise an isolated good point separated by a wide gap can require
very different values there and on the main body. For example
$U=\{0\}\cup([N/\ln N,N]\cap\mathbb Z)$,
$P(i)=10(1-i/N)^{m_0}$ works with $W_0=10$ and the other $W_i=0$
by $(1-1/\ln N)^{m_0}\le \exp(-m_0/\ln N)$.
The zero polynomial fits on the long interval. No degree-$m_0$
polynomial fits those data exactly on all of $U$ by root counting.

At the other extreme a factor slightly **above** one instead of
$1/2$ on the denominator allowance is too weak for this method.
On a full interval of integer length $A$, rounding each coefficient
in the binomial basis based at its left endpoint to the nearest
multiple of $1/H$ costs at most
$\sum_{j=0}^d\binom{A}{j}/(2H)$ in values for a polynomial of
degree $d$. For $1\le d\ll m_0$ this sum of binomials is at most
$\exp(d\ln(A/d)+O(d))$. The question is whether proximity
to integers can save a positive fraction of that exponent.
