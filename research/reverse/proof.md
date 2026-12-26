# Quantitative reachability in both directions

Write $d(n,w)$ for the minimum number of allowed operations from $n$
to $w$. For $L$ sufficiently large set
$$
                    F(L)=L^2\frac{\ln\ln L}{\ln L}.
$$

**Theorem.** For all positive integers $n,w$ with $3\nmid w$ and
$L=\log_2\max(n,w)$ sufficiently large,
$$
                         d(n,w)=O(F(L)).
$$
In particular this also bounds the length in [OEIS A125731](https://oeis.org/A125731)
from 1 to any unit. If $3\mid w$ the only possibility is a word of
halvings, since after any $U$ all states are units modulo 3.

The [forward estimate](../recurrence/moment.md) handles $n$ to 1.
We prove the other half by constructing paths backwards from $w$.
This argument is computer assisted. The quadratic bound in both
directions is now [formalized in Lean](../../LEAN.md#targets-coprime-to-three).
The interpolation improvement remains outside Lean. This proof uses only
the pinned [upstream result](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex),
the exact [finite checks](check.py) described below and the elementary
arithmetic estimate of [the interpolation argument](../recurrence/ladder.md)
with [its smaller coefficients](../recurrence/moment.md) for this half.
In particular it does not require the forward descent certificates
for the estimate on $d(1,w)$.

## 1. Reverse notation and the local alternative

We use $y$ for the current positive unit. In reverse order take
doublings and inverse ups $t\mapsto(t-1)/3$, the latter only with
positive integral result. We keep all endpoints units. If the counts
of inverse ups and doublings are $a,b$ then the result is
$$
                    z=r y-C,\qquad r=2^b/3^a,\quad C=c/3^a .
$$
Here $c$ is a nonnegative integer. This is the same $C$ as in the
forward notation $r y=z+C$ for going from $z$ to $y$. A second
reverse word of ratio $s$ and offset $E$ gives total ratio $sr$
and offset $sC+E$. Write $I_x$ for the windows $1/2+\mathcal W_x$
of upstream Proposition 1.2, indexed by $x\bmod128$.

**Local alternative.** For every sufficiently large unit $y$ at least
one of these options is available.

1. A bounded word of ratio $r<1$ with $C\le K(1-r)$, $K=12/5$.
2. A dyadic rational $d$ in $[1/2,5/2]$, with $2^s d$ integral,
   and an integer $k$ with
   $$
     3^k\mid y-d,\qquad 3^k\ge3^{12}2^s .
   $$
   The congruence uses dyadic denominators. The possible $d,s,k$
   can be drawn from a fixed finite list.

Here is the first check in [check.py](check.py). At depth $k$ work
modulo $m=3^k$. A state $(p,c)$ represents a word of $k-1$ inverse
ups and $\log_2 p$ doublings with output $(p y-c)/(m/3)$, integral
and a unit throughout the residue. Initially $k=1$ and $(p,c)=(1,0)$.
For option 2 try the largest power $q=2^s\le3^{k-12}$ at $k\ge12$
and take $d=(qy\bmod m)/q$ with least nonnegative residue.
Otherwise extend to the three residue children. Try extra doublings,
multiplying $p,c$ by two each time. To follow these by an inverse up,
replace the current $c$ by $c'=c+m/3$. The output $(py-c')/m$
is integral and a unit precisely when the numerator modulo $3m$ is
$m$ or $2m$. At that point $5c'\le12(m-p)$ proves option 1. Other
words can be kept for the next depth. Any pruning loses only possible
witnesses. An empty unresolved child or an unfinished tree is an
error. Every word tested comes from this finite tree, so positivity
of all intermediate values for sufficiently large $y$ follows from
their positive linear coefficients. For example the bounds on $k$
and $p\le256m$ keep the tested counts below 110 individually.

## 2. The two replacement rules

A displacement $d$ in a later round need no longer be from the
finite list. Suppose
$$
 \tfrac12\le d\le4.81,\quad 2^s d\in\mathbb Z,\quad
 k=v_3(y-d),\qquad
                 3^k\ge(3^{12}/4) 2^s .                       \tag{2}
$$
Use the exact valuation, which is finite since $y$ is large. In
particular $k\ge11$ and $3^k\le2^s(y-d)$. We will maintain
$s=O(\log y)$, so each rule costs $O(\log y)$ operations.

Put $\alpha=\log_2 3$, $B=\lceil\alpha k\rceil$, $u=2^B/3^k\in[1,2)$.
Try parameters
$$
  1\le j\le5,\quad 0\le l\le9,\quad a=k-j,\quad b=B-l,\quad
  r=2^b/3^a=f u,\qquad f=3^j/2^l .
$$
Then $a\ge2$ and $b\ge s+7$ since $3^{12}/(4\cdot2^9)>2^7$.
For $m\in\{1,2,4,5\}$ the candidate
$$
                        x=m+r(y-d)
$$
is a positive integer congruent to $m$ modulo 128, and
$v_3(x-m)=j$. Thus $x$ is a unit, and the upstream criterion gives
the desired reverse path when
$$
                        r\ge133/200,\qquad rd-m\in I_m.          \tag{3}
$$

### Direct success for $5/2\le d\le4.81$

After reaching $x$ optionally follow a reverse word from $m$ having
$i<j$ inverse ups and $t$ doublings. In addition to the empty word
for each $m$, allow

| $m$ | Word in reverse order | $(i,t)$ |
|---|---|---|
| 2 | $2\to4\to1$ | $(1,1)$ |
| 4 | $4\to1$ | $(1,0)$ |
| 5 | $5\to10\to20\to40\to13\to4\to1$ | $(3,3)$ |

It lifts since the difference is initially divisible by $3^j$ and
stays divisible by at least 3 after these operations. All values are
positive and units. The final point is $m'+R(y-d)$ for the displayed
word's endpoint $m'$ and $R=r2^t/3^i$.

For each choice above the constraints (3) and $R\le999/1000$
are a strip in $(u,v)$ with $v=ud$, or a union of strips.
Explicitly the allowed ranges, intersected with $1\le u\le2$, are
$$
 \frac{133}{200f}\le u\le\frac{999}{1000 f}\frac{3^i}{2^t},
                 \qquad v\in (m+I_m)/f .
$$

The checker cuts the $u$ axis at the endpoints of nondegenerate
ranges. On every closed slice $[L,H]$ it verifies that the strips
present throughout the slice cover the entire interval
$[5L/2,4.81H]$ in $v$. Thus direct success is always possible.

### Switching for $1/2\le d\le5/2$

Here choose $m=1$. The checker verifies that $(1+I_1)/f$ over our
pairs $(j,l)$ covers $[1/2,5]$. This covers $ud$, and
$2\le rd\le 2.53$ by $I_1=[1,1.53]$, so $r\ge 4/5$.
Use (3) to reach $x=1+r(y-d)$.

Lift a reverse loop at 1 with exactly $j-1$ inverse ups, to consume
all but one trit of the precision. For $j\le4$ reverse $j-1$ copies
of $UDD$. For $j=5$ use the reverse of the forward loop
$$
       1\to4\to13\to40\to20\to10\to5\to16\to8\to4\to2\to1.
$$
It has four ups and **seven** halvings and ratio $128/81$. The loop
ratio $s_0$ is thus at most $(4/3)^3$ in every case. By the exact
valuation in (2), the lifted loop ends at $1+3t_0$ with $t_0$ a
positive unit. Apply one inverse up to reach
$$
            z=R_0(y-d),\qquad R_0=r s_0/3,\qquad
            R_0 d\le 2.53\cdot64/81<2,\quad R_0<4.              \tag{4}
$$
Removing the constant 1 at this step is what ensures strict progress
at the next replacement. The seven-halving loop keeps the upper bound
on $R_0d$ small enough for the direct success region.

### Reproduction

With the upstream variable pointing to the specified external checkout,
from the repository root run

```sh
python3 -B research/reverse/check.py
```

The real calculations use exact rational endpoints. The tree uses
only integer arithmetic. Expected output is

```
switch cover verified
success cover verified with 78 strips in 11 slices
last frontier depth 57 nodes inspected 9717
local leaves 17822 shadow leaves 538
```

The tree stops some nodes before branching. A successful local word
is counted on the child that it covers. Only unresolved children are
added to the next frontier.

## 3. A bounded number of replacements

Set $\theta=999/1000$. Start with the local alternative at $y$.
A local word already decreases by a fixed factor since its ratio
is strictly below one and belongs to a finite set, and its offset
is nonnegative. Otherwise take the initial $d$ of option 2 and invoke
Section 2. Direct success finishes a decrease, since the offset of
the actual word is nonnegative.

After switching, start at (4) and accumulate local words for as long
as the total ratio $R$ is above $\theta$, stopping on another shadow.
Write the accumulated local ratio and offset as $s',E$. Then
$$
         Y=R(y-d)-E,\qquad R=R_0s',\qquad E\le K(1-s').
$$
The last inequality is preserved by composition. There can be only
boundedly many local words by $R_0<4$ and their finite set of
contraction factors. While $R>\theta$, $Y$ is large enough for the
local test whenever the original $y$ is sufficiently large. If
$R\le\theta$ we have finished the decrease.

Suppose instead there is another shadow $e$ at $Y$, with
$2^{s_e}e$ integral and $3^h\mid Y-e$, $3^h\ge3^{12}2^{s_e}$.
Set
$$
                     d'=d+(E+e)/R .
$$
Then
$$
  d'\ge d+1/8,\qquad
  d'\le \frac{K+5/2}{R}+\frac{2-K}{R_0}
      <\frac{4.9}{.999}-.1<4.81 .
$$

Let $A_*,B_*$ be the current total inverse ups and doublings from
the original $y$ to $Y$, so $R=2^{B_*}/3^{A_*}$. Then
$$
  y-d'=(Y-e)/R,\qquad
  2^{B_*+s_e}d'\in\mathbb Z,\qquad
  3^{A_*+h}\mid y-d'.
$$
For integrality, use $Y=Ry-C$ for the actual word, so
$d'=(C+e)/R$ with $3^{A_*}C$ integral. Now
$3^{A_*+h}\ge3^{12}2^{B_*+s_e}/R$ and $R<4$. Thus (2) holds again.

Discard the current path and start afresh from $y$ with this $d'$.
There are boundedly many replacements since $d$ increases by at
least $1/8$ each time and remains bounded. All denominator exponents
$s$ and counts stay $O(\log y)$ by the estimate following (2),
inductively over this bounded number of rounds. The successful
reverse word has $O(\log y)$ operations and ratio bounded away from
both zero and one. For the lower bound on ratio, note that a final
local word has ratio in a fixed positive finite set, (4) has an
absolute lower bound, and direct success has $r\ge133/200$ with a
bounded suffix.

Iterate this construction until reaching a bounded unit. Such units
have bounded distance from 1 by the upstream theorem. Reading the
words forward proves the quadratic estimate for $d(1,w)$.

## 4. The same saving in the reverse direction

For a successful decrease $z=R y-C$, write $y-C/R=z/R$.
The displacement $C/R$ is a sum of a bounded number of rationals
$$
                  c_i\,3^{a_i}/2^{b_i}
$$
with $c_i$ from a fixed finite rational set, $a_i,b_i\ge0$ bounded
by $O(\log y)$ and $|b_i-\alpha a_i|=O(1)$. For local words this
is immediate. Otherwise start at the initial $d$ and use each
increment $(E+e)/R$ above. The local quantities $E,e$ come from
finite sets. For final direct success the displacement is $d-m'/R$
and for a final switch with local words it is $d+E/R$.

Consequently a block of $m$ decreases gives, after multiplying by a
fixed positive integer to clear all $c_i$ denominators, an identity
$$
                 x+\sum_{i=1}^s c_i\,3^{a_i}/2^{b_i}
                   =3^A Y/2^B ,
$$
where $x,Y$ are the scaled initial and final integers and $A,B$ are
the total inverse ups and doublings. Indeed the displacements compose
by division by the preceding ratios. For $M=C_*m$ with a sufficiently
large fixed integer $C_*$ we have $s\le M$, $c_i$ integral with
$|c_i|\le2^M$, and $|a_i-\beta b_i|\le M$ where $\beta=\log_3 2$.

Here are details of switching the two primes in
[the sparse arithmetic argument](../recurrence/ladder.md#4-a-sparse-arithmetic-bound).
Write $X=\log_2 x$, assume $X^{1/3}\le M\le X^{2/3}$, and take
$K=\lceil C X\ln\ln X/\ln X\rceil$ as in
[the common-divisor improvement](../recurrence/moment.md).
Its geometric-progression lemma applies with $3^K\mathbb Z$ in
place of $2^K\mathbb Z$. Indeed the only use of the modulus in the
moment argument is that it is larger than twice the propagated
error. Choose $1\le t\le X^{1/4}$ and $v\ge1$ with
$\epsilon=|t\ln2-v\ln3|\le2 X^{-1/4}$ by the pigeonhole principle.
As there, unique factorization and the distinct integer powers give
$\frac15\ln X\le\ln(1/\epsilon)\le10 X^{1/4}$ for large $X$.
Use the lemma's sample length $N=4\lceil8X/\ln(1/\epsilon)\rceil$.

If $A$ exceeds a large constant times $MK$, select
$a_0\in[0,A-vN]$ so at least half of $a=a_0+vj$, $0\le j\le N$,
have $a+K\le A$ and distance $>2K$ from all $a_i$. This follows by
averaging since only $O(MK)$ positions are excluded and
$vN=O(X^{5/4})=o(MK)$. For $b=\lceil a_0/\beta\rceil+tj$ we have
$|\beta b-a|=o(K)$. At each selected position,
$$
         \frac{2^b}{3^a}
           \left(x+\sum_{a_i<a} c_i 3^{a_i}/2^{b_i}\right)
           \in3^K\mathbb Z .
$$
Indeed $b_i\le b$ in the retained sum and the omitted terms vanish
modulo $3^{a+K}$ with dyadic denominators. Thus the progression of
$x2^b/3^a$ is within $O(e^{N\epsilon}M 2^M 3^M)\le2^{X^{3/4}}$
of the coarse lattice at half the positions. Its first and last terms
are in $[2^{X/2},2^{2X}]$. Reverse it if necessary to give common
ratio $e^\epsilon$. This contradicts the geometric-progression lemma,
proving $A=O(MK)$. Since $2^B/3^A<1$, this bounds all operations.

Finally take $L=\log_2 w$ and $m=\lceil\sqrt L\rceil$. There are
$O(L/m)$ full blocks. At $X\ge L^{4/5}$ the range of $M$ just used
is valid for large $L$, so the cost per block is
$O(mL\ln\ln L/\ln L)$. At smaller $X$ use $O(m L^{4/5})$ directly.
The incomplete block costs $O(L^{3/2})$ at worst. This proves the
stated estimate.
