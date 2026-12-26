# Optimal typical length from a fixed source to a variable target

This is a reverse analogue of [the speed theorem](../speed/proof.md).
It uses a new restart lemma that requires no finite computation beyond
upstream Proposition 1.2. The uniform estimate used for the last part
of the path in reverse order is [the reverse quadratic bound](proof.md).
The argument here is outside Lean.

Write $\alpha=\log_2 3$. A unit means a positive integer prime to
three. From a unit $x$ consider doubling and inverse ups
$t\mapsto(t-1)/3$, requiring outputs to be units. Write $a,b$ for
the numbers of inverse ups and doublings. The gain is $r=\alpha a-b$.
On unbiased ternary residues conditioned to be units ignore positivity
and write $B_a$ for the least number of doublings needed through $a$
inverse ups. This is a function of the first $a+1$ trits, lowest
first. Put
$$
   \nu=\lim_{a\to\infty}\frac{\mathbb E B_a}{a},\qquad
   c_{\rm rev}=\frac{1+\nu}{\ln 3-\nu\ln 2}.
$$

**Theorem.** The limit exists, with $0<\nu\le1$. For every fixed
positive source $w$, on the units in natural density,
$$
                       \frac{d(w,x)}{\ln x}\to c_{\rm rev}.
$$
Here $d$ measures forward distance. For fixed positive tolerance
the counts up to $N$ violating the lower and upper estimates are,
respectively, $O(N^{1-c})$ and $O(N e^{-c'\sqrt{\ln N}})$ with
$c,c'>0$. The constant is computable by finite upper and lower
bounds. In particular this treats $w=1$, the direction of
[OEIS A125731](https://oeis.org/A125731).

## 1. The residue model

Let $\mathbb E_i$ condition on first trit $i=1,2$.
After any fixed successful prefix involving $a$ inverse ups,
a change of $3^{a+1}t$ in the input translates the output by
$3\cdot 2^b t$. Thus if the prefix depends only on the first
$a+1$ trits the remaining trits above the first one at the output
are again unbiased. The same reasoning permits tests at arbitrary
finite precisions without assumptions on independence between paths.

By doubling if necessary to get $1\bmod3$, then doubling twice more
if the result is $1\bmod9$, we can take an inverse up, always
using at most three doublings. For the input after the first
adjustment the three residues $1,4,7\bmod9$ are equally likely,
and give output trits $1,1,2$. Iteration therefore costs
$1/3+2/3=1$ doubling per inverse up in expectation after the first
step. Also, for small $p>0$, the probability $B_a\le pa$ is
exponentially small. For each fixed word ending in an inverse up
integrality determines one class modulo $3^a$, of probability at
most $3^{1-a}$. The number of words with this budget is at most
$\binom{a+\lfloor pa\rfloor}{a}$.

The sequence $M_a=\max_i\mathbb E_i B_a$ is subadditive by optimizing
in blocks. Its two component means differ by at most one, by doubling
to interchange first trits. Hence
$\nu=\inf_{a\ge1}M_a/a$ exists and lies in the claimed interval.
For every $\epsilon>0$, choose a fixed block length $k$ with
$(M_k+1)/k<\nu+\epsilon$. Before each block double if needed to
make the first trit 1. The optimal block costs excluding this
adjustment are iid, and the remaining fewer than $k$ steps can be
handled at cost at most $3k$ doublings. Bounded-variable concentration
gives exponential upper deviations above $\nu+2\epsilon$. Together
with convergence of the means and $0\le B_a\le3a$, this proves
convergence in probability of $B_a/a$ to $\nu$. In particular for
$p<\nu$ and fixed $0<c<C$,
$$
     \Pr(\exists a\in[ch,Ch]: B_a\le pa)=o(1).                  \tag{1}
$$
As in the forward proof, use monotonicity of $B_a$ and a finite
grid sufficiently fine in $a/h$. All of this holds with either
first trit prescribed.

## 2. Reverse restart via one movable halving

There are a fixed open interval $J\subset(0,1)$, bounded away from
zero, and fixed $P$ such that for any positive integer $y$ and any
$A\ge P+2$, $B\ge1$ with $R=2^B/3^A\in J$, there is a unit $z$
with a **forward** path from $y$ to $z$ of counts $A,B$ and
$$
                           z=y/R+O(1).                         \tag{2}
$$
The constant here and the constants used to choose $A,B$ may be
very large.

Indeed take a forward prefix of $P$ ups with a single halving
inserted before the last $l$ of them, where $P$ is even. It is
legal whenever $l\equiv y\bmod2$, and the resulting integer is
$$
               y_l=\frac{3^P(2y+1)-2+3^l}4.
$$
For $l$ restricted to $i+128\mathbb N$ with $i=y\bmod2$, this
integer has constant residue modulo 128 because
$3^{128}\equiv1\bmod512$. Write $T=3^P R/2$. We want
$$
                z\in (y_l+I_{y_l})/T,\qquad z\equiv1\bmod3 ,
$$
where $I_s$ is the offset window from Proposition 1.2. This suffices
for $T\in(1,2)$, as $A-P\ge2$ and the remaining ratio is $T$.

To choose the constants let $\Delta>0$ be the minimum, over the
128 windows, of the length of a longest component. Choose
$T_0\in(1,2)$ for which
$$
             3^{128j}/(4T_0),\qquad j\ge0
$$
is dense modulo 3. For instance take $1/(12T_0)\in(1/24,1/12)$
with a base-$3^{128}$ expansion containing all finite words, so
shifting digits gives the assertion. Multiplication by 3 preserves
density. Thus for **both** parities $i$, a finite list of
$3^{i+128j}/(4T_0)$ has all circular gaps less than $\Delta/3$
modulo 3. This persists on a small open interval around $T_0$.
Choose $P$ larger than every exponent in both lists and take $J$
from this interval by scaling by $2/3^P$. The intervals for $z$
above contain translates of one interval of length at least
$\Delta/2$ by these lists, so one contains a positive integer
congruent to 1 modulo 3. Their positions prove (2).

For any nonnegative integer $q$ one may therefore take
$$
             q+1\le B\le q+C_1,\qquad A\ge P+2,\quad R\in J    \tag{3}
$$
with a fixed $C_1$. Indeed $\{B/\alpha\}$ visits any given open
arc with bounded gaps by irrational rotation and compactness.
Increasing the starting index by a fixed amount ensures the
lower bound on $A$. These choices can also be made by finite search,
using rational subintervals of the open conditions.

## 3. Exponential lower deviations

Write $v_*=\nu/(\alpha-\nu)$. We show for $0<v_0<v_*$ that
$$
 \Pr(\text{gain at least }H\text{ with at most }v_0H
                     \text{ doublings})\ll e^{-cH}.             \tag{4}
$$
Use strict gain records as in [the forward proof](../speed/proof.md).
A crossing from below overshoots by at most $\alpha$.
At a record of gain $r$ the state has the form
$$
         y=2^{-r}x-\delta,\qquad
         \delta=\tfrac13\sum_i 2^{r_i-r},
$$
where $r_i$ are the cumulative gains immediately after the inverse
ups so far. In particular $\delta\le a/3$. All residue events with
finite budgets may be evaluated on sufficiently large representatives,
so positivity of states in (2) will cause no problem.

Choose $v_0<v<v_*$ and small $\eta>0$ with
$(v+2\eta)/(1-2\eta)<v_*$. Let $h$ be a large integer and
$t=\lfloor\eta h\rfloor$. Consider a block between the first records
at levels $jh,(j+1)h$, for $j\ge2$. Suppose that the starting
doubling count is in $[L,L+t)$ for some known multiple $L$ of $t$,
the block uses at most $vh$ doublings, and at its start
$\delta\le C_0h$ with $C_0$ fixed. Put
$$
 A_-=\lfloor(jh+L)/\alpha\rfloor,\qquad
 A_+=\lceil((j+1)h+\alpha+L+t+vh)/\alpha\rceil.
$$
We will cover such successes by an event of the first $A_++1$ trits
with conditional probability $o(1)$ given **any** initial $A_-$
trits, uniformly in $j,L$ as $h\to\infty$.

Take first crossings of levels from $jh+\eta h/2$ to $jh+\eta h$
at spacing $2\alpha$. These are $\gg h$ records with gains separated
by at least $\alpha$. Their $\delta$ sum is $O(h)$, since the starting
offset is $O(h)$, the block has $O(h)$ inverse ups, and each
contribution decays geometrically over the later selected records.
At least half of the records thus have $\delta\le D$ for a fixed $D$.

We can first exclude the case that at one of these crossings the
cumulative doubling count $b<C_1$, with $C_1$ from (3).
Indeed at the block start there are $O(h)$ choices of cumulative
counts $(a_s,b_s)$ by their ranges and $O(h)$ shifts for the value
$\lfloor2^{b_s}x/3^{a_s}\rfloor+l$ by the offset bound. Given the
first $a_s\ge A_-$ trits the higher trits of the input make each
shift unbiased, since $2^{b_s}$ is prime to three. Reaching that
level requires $\gg h$ inverse ups, and with fewer than $C_1$
doublings there are just polynomially many possible words through
the crossing. The integrality test in Section 1 thus gives a
conditionally exponentially small bound. Only consider words
within the precision $A_++1$.

At each of the remaining selected records with small $\delta$, state
$y$, counts $a,b$ and gain $r$, apply (3) with
$$
           q=b-\max(C_1,t\lfloor b/t\rfloor),\qquad
           a_0=a-A,\quad b_0=b-B .
$$
Then $b_0\ge0$, $b_0$ lies within $C_1$ of a multiple of $t$,
$A=O(\eta h+1)$, and
$$
             \alpha a_0-b_0=r+\log_2 R.
$$
In particular $a_0\ge A_-$ for large $h$, since $b_0\ge L-C_1$
and $r\ge jh+\eta h/2$. By (2) some unit
$$
                    z=\lfloor 2^{b_0}x/3^{a_0}\rfloor+l,
                    \qquad |l|\le C_2
$$
with fixed $C_2$ can follow the reverse of the new forward word to
$y$ and continue to the block end. The whole path keeps units,
including along the reversed word since $y$ itself is a unit.
The counts $a',b'$ from $z$ satisfy
$$
   b'\le vh+t+C_1,\qquad
   \alpha a'-b'\ge(1-\eta)h-\alpha .
$$
They imply $b'/a'\le p<\nu$ for some fixed $p$ and
$c_3 h\le a'\le A_+-a_0=O(h)$.

For each possible pair $a_0,b_0$ test the bounded list of shifts
for such a fast path. Each pair has conditional probability $o(1)$
by exposing through trit count $a_0$, using the invertible
multiplier and (1), and the test uses at most $A_++1$ trits.
There are $O(1)$ choices of $b_0$ by rounding and $O(h)$ of $a_0$
for each. Each pair accounts for only boundedly many selected
records by gain separation and the bounded range of $\log_2 R$.
Thus a successful block requires $\gg h$ successful tests where the
conditional expectation is $o(h)$. This proves the block estimate.

To obtain (4), mark $m=\lfloor H/h\rfloor$ such blocks starting at
level zero along any witness stopped at first passage of $H$.
Total inverse ups are at most $(H+\alpha+v_0H)/\alpha$.
The sum of $\delta$ over marks is $O(H)$ by geometric decay, so
by taking $C_0$ sufficiently large a fixed positive fraction of blocks
satisfies both cutoffs and $j\ge2$ for large $m$. Here we used
$v_0<v$ for the doubling cutoff. Rounded starting counts $L/t$
form a nondecreasing list with maximum $O(m)$, leaving $\exp(O(m))$
possible lists with constant independent of large $h$. For fixed
list the trit ranges of blocks separated by at least
$K>4+v+\eta$ indices satisfy $A_++1\le A_-'$ by monotonicity.
Some positive fraction of all blocks are good in one residue class
modulo $K$. For each choice of those indices iterate the conditional
bound, then sum over lists and at most $2^m$ choices. Fixing $h$
sufficiently large proves (4).

## 4. Transfer to physical paths

Work on $N\le x<2N$, $L_0=\log_2 N$. At any record on a path
of length $O(L_0)$, write $Q=2^r$ and $Y=N/Q$. If $Y$ is large
compared to $L_0$, the current state lies in $[Y/2,2Y]$.
Each possible value corresponds to $O((1+L_0)Q)$ starting integers
for fixed counts, by the offset bound. There are $O((1+L_0)^2)$
count pairs. This gives only polynomial loss in $L_0$ when pulling
back exceptional fractions on such bands. A residue test covering a
fraction $p$ of unit classes and with period at most a constant times
the band height fails or succeeds, as appropriate, at at most
$O(p)$ of the integers in the band.

For the lower bound we may suppose the path to $w$ in reverse order
has $O(L_0)$ steps. If $3\mid w$, remove the last inverse up and
the terminal run of doublings after it. For large $N$ a path to $w$
must use an inverse up, and the remaining endpoint is a unit at most
$3w+1$. All earlier states have to be units since inverse ups cannot
be applied to multiples of three, which doubling preserves.
With $w$ a unit one can simply keep the whole path.
Then the maximum gain $r_{\max}$ is at least $L_0-O(\log L_0)$,
since
$$
         x\le 2^{r_{\max}}(3w+1+a/3).
$$
Mark stages of first additional gain $H=\xi L_0$ until cumulative
gain at least $(1-\beta)L_0$, with $\beta>0$ fixed small.
Each start has $Y\ge N^\beta$. By (4), except on a fraction
$O(N^{-c})$ after transfer, every stage uses more than $v_0H$
doublings. Indeed first passage with this budget can be tested
through $\lceil(H+\alpha+v_0H)/\alpha\rceil+1$ trits, so take
$\xi$ sufficiently small. Gain per stage is at most $H+\alpha$.
The identity
$$
                   a+b=r/\alpha+(1+1/\alpha)b                 \tag{5}
$$
for the prefix gives the lower bound at every fixed tolerance
by taking $\beta$ small and $v_0$ up to $v_*$. Indeed
$(1/\alpha+(1+1/\alpha)v_*)/\ln2=c_{\rm rev}$.

For the upper bound take $p\in(\nu,\alpha)$ and, at current
$y$ with $s=\lfloor\log_2 y\rfloor$, plan through
$a=\lfloor s/(2\alpha)\rfloor$ inverse ups. Outside a fraction
$O(e^{-cs})$ in this dyadic band the plan can use $b\le pa$
doublings by Section 1. Every intermediate state is positive
for large $s$, since even with no doublings the lower bound
$y/3^a-1/2$ holds. Truncate at the first occurrence of maximum
gain. This gives a record of gain between $(\alpha-p)a$ and $s/2$
with doubling count at most $p/(\alpha-p)$ times the gain.
The current state decreases, and each successful stage leaves at
least $\sqrt y-1/2$. The cumulative gain is at most $\log_2 x$
and length so far $O(L_0)$ by (5). At the start of a stage of
bit index $s$ we have $Y\gg 2^s$ since $y\le 2Y$.

Run to bit index below $\zeta\sqrt{L_0}$ with fixed small $\zeta$.
The transfer estimate above on the union of the dyadic bands for
each count pair bounds all failures by
$O(N\exp(-c'\sqrt{L_0}))$ starts. The remaining unit has forward
distance from $w$ at most $O(1+\zeta^2 L_0)$ by the reverse quadratic
estimate and the fixed cost from $w$ to 1. Let $p$ be sufficiently
close to $\nu$ and $\zeta$ sufficiently small. This proves the upper
estimate. Summation over dyadic bands gives the theorem.

## 5. Two-sided approximation

For $h\ge4$ integral take $P_{a,b}$ to be the maximum over first
trits $1,2$ of the conditional probability of a word with counts
$a,b$ ending at a strict gain record. This is a finite rational.
For rational $q\ge0,\ t>0$ put
$$
 Z_h(q,t)=\sum_{\substack{a,b\ge0\\|\alpha a-b-h|\le\alpha}}
             (1+a)P_{a,b}\exp(t(qh-b)).
$$
This is computable by a geometric tail in $b$ times a linear factor.
As in [the forward argument](../speed/tradeoff.md#5-approximating-from-both-sides),
$$
 q<v_*\quad\Longleftrightarrow\quad
                        Z_h(q,t)<1\ \text{for some }h,t.
$$
Indeed the necessity follows by (4) for $b\le v h$ with
$q<v<v_*$ using a slightly larger cutoff below $v_*$ at gain
$h-\alpha$, and then small fixed $t$ with $tq$ below the decay
exponent. For $b>v h$ the weighted tail tends to zero.
For sufficiency, the probability of reaching gain $mh$ with
$b\le qmh$ is bounded above by $Z_h(q,t)^m$ by first passages.
Each piece ends in a record, and given its first $a+1$ trits
there are at most $1+a$ outputs by the offset estimate. Each
remaining tail is uniform above its first trit, by Section 1,
giving the product bound by induction. If $q>v_*$, Section 1
with $\nu<p<\alpha$ and $p/(\alpha-p)<q$ gives probability tending
to one by taking $a=\lceil mh/(\alpha-p)\rceil$. Continuity in $q$
rules out equality too. Enumerate these lower tests alongside the
upper bounds from $M_a/a$ to compute $\nu$.
