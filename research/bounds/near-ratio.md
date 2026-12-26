# Long geometric progressions with exponentially small integer errors

This strengthens the [grid result](grid.md) for **long** blocks. Its
main restriction is different. The large exponents may occupy most
of a period, provided they miss one sufficiently long arc modulo a
single integer. In particular they need not cluster about the grid.
The result applies in either direction. It does **not** give a
uniform power saving.

The key is a short recurrence for a sequence of integers. The
recurrence degree and the height of its coefficients are controlled
by two *different* pigeonhole arguments, joined through polynomial
divisibility. A lower bound for three logarithms then excludes the
resulting recurrence.

## 1. Near-geometric integers

Write $p=3^t,q=2^v$ with $t,v$ positive integers. We also allow
$p=2^t,q=3^v$. Put $r=p/q$ and assume $1/3\le r\le3$. Suppose
integers $W_1,\ldots,W_m$ satisfy
$$
        W_1>0,\qquad |W_{j+1}-r W_j|\le 2^{-\Delta}
                                  \qquad(1\le j<m),
$$
where $1\le\Delta\le\log_2 q$. Write
$$
 Y=\Delta+\log_2 W_1,\qquad D=Y/\Delta,\qquad
 F=\ln(2+D+(\log_2 q)/Y).
$$

**Theorem.** On any sequence with $Y\to\infty$ and
$$
                          D^4 F^3=o(Y),                         \tag{1}
$$
we have $m=O(D^4 F^2)$.

### Two recurrence bounds

Suppose to the contrary, by passage to a subsequence, that
$m/(D^4 F^2)\to\infty$. Truncate at $\lfloor Y\rfloor$ terms if
necessary. This preserves the assumption by (1) and ensures
$m\le Y$. Set $d=\lceil100D\rceil$ and $K=\lfloor m/2\rfloor$.
Then $d=o(m)$, and
$$
                    \ln m=o(\Delta).
$$

For $k=d$ and for $k=K$ there exists a nonzero integer polynomial
$A(Z)=\sum_{i=0}^k a_i Z^i$ satisfying
$$
 \log_2\max_i|a_i|\le \lceil 10Y/k\rceil,\qquad
             \sum_{i=0}^k a_i W_{i+j}=0\quad(1\le j\le m-k).    \tag{2}
$$
Indeed $|W_i|\le 3^{i-1}(W_1+1)$ and hence $\max_i|W_i|\le 2^{4Y}$
for large $Y$. Put $U=2^{\lceil10Y/k\rceil}$ and try all
$(U+1)^{k+1}$ lists in $\{0,\ldots,U\}^{k+1}$ at $j=1$.
There are at most $1+2(k+1)U2^{4Y}$ values, so a difference gives
a nonzero relation. It propagates automatically to each later
shift. If the previous sum vanishes the next has absolute value
at most $(k+1)U2^{-\Delta}<1$ and is an integer.

Take the order-$d$ relation from (2) and let $l_0\le d$ be its
actual degree. It has $l_0\ge1$ since $W_1>0$. Its nonzero last
coefficient defines a rational infinite extension by recurrence
from the first $l_0$ entries, agreeing with the given list at
least through index $m-d$. Let $Q$ denote the primitive
integral minimal polynomial of this infinite sequence,
of degree $l$ with $1\le l\le l_0\le d$. More explicitly,
the annihilators for the forward shift on the infinite sequence
form an ideal in $\mathbb Q[Z]$ containing the order-$d$
polynomial. Take a primitive generator. Constants cannot
annihilate a nonzero sequence.

The order-$K$ polynomial $P$ from (2) annihilates the infinite
sequence too. Applying $P$ to the shift gives a sequence
satisfying the order-$l_0$ recurrence, and its first $m-d-K$
entries vanish by (2). Since $m-d-K\ge l_0$, it vanishes
identically. Thus $Q\mid P$ over the rationals and over
$\mathbb Z$ by primitivity.

Use the logarithmic Mahler measure
$$
  \mathfrak m(A)=\ln |a|+\sum_{\zeta}\ln^+|\zeta|
$$
for leading coefficient $a$ and roots counted with multiplicities.
It is additive under products, nonnegative on nonzero integer
polynomials and at most the logarithm of the sum of absolute
coefficients. The last inequality follows by averaging
$\ln|A(e^{i\theta})|$ on the circle, or on circles of radius
decreasing to 1 that contain no root on their boundary.
Each root contributes $\ln\max(|\zeta|,\text{radius})$ by
the power series for $\ln(1-z)$. Therefore
$$
 \mathfrak m(Q)\le\mathfrak m(P)\ll Y/m+\ln m,\qquad
 \ln\|Q\|_1\le l\ln2+\mathfrak m(Q)=o(Y).
$$
Also $\mathfrak m(Q)=o(\Delta)$ since $D=o(m)$. This last
observation gives $Q(r)\ne0$. Otherwise the primitive factor
$q Z-p$ would give Mahler measure at least $\ln q$.

On the first $l+1$ entries we have
$|W_{i+1}-r^i W_1|\le3^i 2^{-\Delta}$. Evaluate the recurrence
for $Q$ there to obtain
$$
        0<|Q(r)|\le 3^l \|Q\|_1\,2^{-\Delta}/W_1
                     =2^{-Y+o(Y)} .                            \tag{3}
$$

### Separation at the rational power ratio

Write $J=Y/m+\ln m$. For each irreducible integral factor $G$
of $Q$ with degree $s$ we claim
$$
       -\ln|G(r)|\ll s^4(F+\ln m)^2 J.                 \tag{4}
$$
Only factors of positive degree are needed. Take a root $z$ of
$G$ closest to $r$. If the distance is at least $1/10$ this is
immediate. Otherwise $z$ lies in the right half-plane and
$|\log z|$ is bounded for the principal branch. The nonzero form
$$
                \Lambda=\log p-\log q-\log z
$$
is an integral linear combination of $\ln 2,\ln 3,\log z$,
omitting the last term if $z=1$. By
[Matveev, Corollary 2.3](https://www.mathnet.ru/links/11696330cc866d273c92c771a63da235/im314_eng.pdf#page=3)
([DOI](https://doi.org/10.1070/IM2000v064n06ABEH000314)),
$$
       -\ln|\Lambda|\ll s^4(F+\ln m)^2 J.
$$
Indeed the number field has degree $s$ and for $z\ne1$ the three modified
height parameters for $2,3,z$ can be taken comparable to $s,s,J$
respectively. For the third use that the absolute logarithmic
height of $z$ is $\mathfrak m(G)/s\le \mathfrak m(Q)/s=O(J/s)$.
The additional degree factor is $s^2$. Importantly, take the
parameter $B$ of equation (1.3) in that reference. Since $\log z$
has coefficient $-1$ and is last, $B\ll1+s(\log_2 q)/J$ and
both logarithmic factors are $O(F+\ln m)$, using $s\le d$ and
$J\ge Y/m$. This version applies without an independence
hypothesis. When $z=1$ the two-logarithm bound with constant
height parameters instead gives
$-\ln|\Lambda|\ll\ln(2+\log_2 q)\ll F+\ln m+\ln(Y/m)$,
which suffices too. Since $|\Lambda|\ll|r-z|$ this gives
the needed bound for the closest root.

To avoid paying again at each conjugate, let $a$ be the leading
coefficient of $G$. Its discriminant is a nonzero integer. Thus
$$
  1\le |a|^{s-1}\prod_{\{i,j\}}|z_i-z_j|
     \le \left(\prod_{z_j\ne z}|z-z_j|\right)
                      2^{s^2}\exp(s\mathfrak m(G)),
$$
where the first product runs over unordered pairs of roots.
The second inequality bounds each factor not involving $z$
by $2\max(1,|z_i|)\max(1,|z_j|)$. Now
$|r-z_j|\ge|z-z_j|/2$ by closest-root choice. Multiplying
proves (4).

Sum (4) with multiplicity, using $\sum s=l$, to find
$$
 -\ln|Q(r)|\ll d^4(F+\ln m)^2 J=o(Y).
$$
For the last estimate write $m=D^4 F^2 u$ with $u\to\infty$,
so $D^4(F+\ln m)^2/m=O((1+\ln u)^2/u)=o(1)$.
Also $D^4(F+\ln m)^2\ln m\le D^4(F+\ln Y)^3=o(Y)$
by writing $Y=D^4 F^3 w$ with $w\to\infty$.
This contradicts (3) and proves the theorem.

**General separation bound.** For applications without the preceding
height assumptions, in particular [the rank argument](../recurrence/ranks.md),
let $A$ be any integer polynomial of degree $l\ge1$ with $A(r)\ne0$
and the same $p,q,r$ as in Section 1. Then
$$
 -\ln|A(r)|\ll l^4 \ln(2+l)\ln(2+\log_2 q)(1+\mathfrak m(A)).
$$
Repeat the closest-root proof with each irreducible factor $G$
of $A$, taking the third height parameter comparable to
$1+\mathfrak m(G)$ and using Matveev's alternative parameter
$B^*=\max(t,v,1)$ in Corollary 2.3. Formula (4) then holds with
$\ln(2+s)\ln(2+\log_2 q)(1+\mathfrak m(G))$ in place of
$(F+\ln m)^2J$. Sum with multiplicity as above.

## 2. A missing arc among the exponents

Return to a [sparse expansion](../recurrence/ladder.md#4-a-sparse-arithmetic-bound)
$$
 x+\sum_{i=1}^s c_i 2^{b_i}3^{-a_i}\equiv0\bmod 2^B,
 \qquad s\le M,\quad |c_i|\le 2^M,\quad |b_i-\alpha a_i|\le M
$$
with $X=\log_2 x$ large, positive integers $x,M$, integral
coefficients, nonnegative exponents and $\alpha=\log_2 3$.
Suppose $1\le G\le v\le X$ are integers satisfying
$$
    \left(\frac XG\right)^5\ln^3(2+X/G)=o(X),\qquad M=o(G).          \tag{5}
$$
Suppose for some $0\le u\le v-G$ every relevant shifted residue
obeys
$$
             (b_i+u)\bmod v\ \le v-G \qquad (b_i<B).            \tag{6}
$$
In words, the residues of the exponents together with zero leave
a circular gap of size at least $G$ modulo $v$.

**Corollary.** Under (5)–(6),
$$
                   B=O\big(v(X/G)^4\ln^2(2+X/G)\big).                \tag{7}
$$

Assume to the contrary that the ratio in (7) is unbounded and
pass to a sequence on which it tends to infinity. Choose an integer
$m$ with
$$
      (X/G)^4\ln^2(2+X/G)=o(m),\qquad m=o(G),\qquad mv\le B .
$$
This is possible by (5). Let $t$ be nearest to $v/\alpha$,
$p=3^t$, $q=2^v$. In particular $p/q\in[1/3,3]$.
Group terms by $j=\lfloor (b_i+u)/v\rfloor$ and retain $j<m$.
All these terms have $b_i<B$. Set
$$
         w=\left\lceil(v-G-u+M+m)/\alpha\right\rceil .
$$
Multiply the original congruence by $2^u3^w$. For each retained
term write $s_i=b_i+u-jv\in[0,v-G]$ and note that
$$
  \alpha(a_i-jt)\le s_i-u+M+m\le\alpha w .
$$
The new digit at $j$ is therefore an integer
$$
 C_j=\sum_{\text{group } j} c_i2^{s_i}3^{w+jt-a_i},
 \qquad |C_j|\le2^{v-G+O(M+m)}.
$$
The size bound follows from
$s_i+\alpha(w+jt-a_i)=u+\alpha w+b_i-\alpha a_i+j(\alpha t-v)$.
Terms with $j\ge m$ disappear modulo $q^m$. Thus, with
$x'=2^u3^w x$,
$$
               x'+\sum_{j<m} C_j(q/p)^j\equiv0\bmod q^m.
$$
As in [the grid proof](grid.md), the quantities
$$
 W_j=\frac{1}{p}(p/q)^j
            \left(x'+\sum_{i<j} C_i(q/p)^i\right),
       \qquad 1\le j\le m
$$
are integers satisfying $q W_{j+1}=p W_j+C_j$. Also
$x'=2^{X+v-G+O(M+m)}$, so $W_1>0$ with
$\log_2 W_1=X-G+O(M+m)$. The theorem applies with
$\Delta=G/2$, $Y\asymp X$, $D\asymp X/G$ and $F\asymp\ln(2+X/G)$.
It gives $m=O((X/G)^4\ln^2(2+X/G))$, a contradiction.

For example, fix $\eta\in(0,1/5)$ and take
$v=\lfloor X\rfloor$, $G=\lceil X^{1-\eta}\rceil$,
$M\asymp X^{1/3}$. If $\eta<1/12$ and there is such an empty arc,
the cost of the block in the [path input](halving.md#path-input)
is $O(X^{1+4\eta}\ln^2 X)$, strictly below the direct
$O(X^{4/3})$ bound. For a fixed positive proportion $G/v$
this improves to $O(X)$ even if the exponents cover
most residues modulo $v$.

The same calculation for ternary congruences uses bit weights
$\alpha b_i$ and $a_i$ for terms $3^{b_i}2^{-a_i}$. Replace
$v,G,u$ in real size estimates by $\alpha v,\alpha G,\alpha u$,
take $t$ nearest to $\alpha v$ and increase the allowance for
rounding in $w$ to $2m$. This is the other choice of $p,q$
in Section 1.

The obstruction to a uniform conclusion remains substantial.
For $M$ unrestricted residues one can only guarantee a circular gap
of order $v/M$ by counting. Substitution into (7) loses a fourth
power of $M$, whereas a power saving would require loss strictly
smaller than the first power.
