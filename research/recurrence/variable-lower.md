# Slowly growing exception budgets, lower bound on length

Let $L_n=\log_2 n$ and $c_0=3/(2-\alpha)$, where
$\alpha=\log_2 3$. Thus $c_0 L_n=(3/\ln(4/3))\ln n$. Write
$\tau_e(n)$ for the shortest physical length to 1 under the hard
cap of $e$ exceptions, with value $+\infty$ if necessary.

**Theorem.** For every real $E\ge1$, with absolute $A,c>0$,
$$
 \frac1N\#\{2\le n\le N:\tau_{\lfloor E\rfloor}(n)
                <c_0 L_n-A\sqrt{L_n E}\}\ll \exp(-c E). \tag{1}
$$
In particular, for every real $u\ge1$, outside a fraction
$O(\exp(-c u))$ the following bounds hold **simultaneously**:
$$
       \tau_e(n)\ \ge\ c_0 L_n-A\sqrt{L_n(e+u)}
                  \qquad(e=0,1,2,\ldots).
$$
Indeed apply (1) with $E=e+u$ and sum. The result uses only the
finite estimates of [aggregation.md](aggregation.md) and
[merge.md](merge.md), independent of the upstream covering or the
uniform relaxed bound. It is outside Lean.

Together with the [upper construction](variable-upper.md), this
addresses budgets growing arbitrarily slowly. For example on
$[N,2N)$ if $e=e(N)\to\infty$ with $e=o(\log N)$, the improvement
over $c_0L_n$ has order $\sqrt{L_n e}$ with probability tending to 1.
This statement concerns variable budgets, beyond taking the small-rate
limit of the curve of coefficients for fixed rates.

## 1. A finite maximal estimate

[Equation (5) of the aggregation proof](aggregation.md#3-the-tail-estimate-for-all-exception-counts)
implies the following. From the family of states
$$
       3^a(x+\omega)+Z,\qquad 0\le Z\le D+1,\qquad D=100000, \tag{2}
$$
where $x$ has fresh unbiased integer bits, $\omega\in[0,1)$ is fixed,
the values are integral and the nonnegative integer exponents span at
most $\sqrt t$, the probability of **any** path from **any** member,
ending at some halving $j\le t$, with at most $E$ exceptions and
saving
$$
                      j/2-p\ge C\sqrt{t(E+y)} \tag{3}
$$
is $O(\exp(-10(E+y)))$ for $y\ge0$. Here $p$ is the up count, $t$ is a
positive integer, and $C$ is an absolute constant chosen large enough.

Two details justify this use of that proof. One may replace 200 there
by any larger fixed constant, as its only lower requirement was in
the counting of good marked times. The ordinary-family bound holds
for every such constant. Also a bound at **exactly** $t$ halvings
costs at most a factor two in probability to extend to the maximum
up to $t$. Take the earliest successful $j$ with a fixed choice of
witness, testing only the low $j$ bits. Continue by ordinary steps
through $t$ halvings. Conditional on these low bits, the remaining up
count has the fair binomial law because the multiplier on unexposed
bits is odd. Thus with probability at least $1/2$ no saving is lost.

## 2. Transferring to many possible record positions

Take $n$ uniform on $[N,2N)$ with $N$ a power of 2 and put $L=\log_2 N$.
Assume $L$ large and $1\le E\le L$. At cumulative counts $(a,b)$,
write the gain and saving as
$$
 r=b-\alpha a,\qquad d=b/2-a,\qquad
 r=\beta b+\alpha d,\quad \beta=1-\alpha/2>1/5 .
$$
The current state has the form $3^a n/2^b+Z$, with $Z=C'/2^r\ge0$
from the affine offset $C'$ of the path. We will test possible
continuations even without checking reachability of this state.

Set $T=\sqrt{LE}$, $\delta=1/200$, and for $i=0,1,\ldots$ take
$$
 s_i=(1-\delta)^i L,\quad r_i=L-s_i,\quad t_i=\lfloor s_i/4\rfloor.
$$
Use only indices with $s_i\ge T/2$. For $0\le b\le c_0 L$ integral
call $(i,b)$ bad if for some $a\ge0$ integral with
$r\in[r_i,r_{i+1}]$, and $Z\in[0,D]$ making the current state
integral, a continuation from that state with at most $E$ exceptions
ends at some one of its first $t_i$ halvings with saving at least
$$
       C_1\sqrt{s_i\left(E+i+1+\ln(1+|d|/\sqrt L)\right)} . \tag{4}
$$
This saving counts only operations of the continuation. We claim that
with probability $1-O(\exp(-cE))$ the pair $(0,0)$ is not bad, and
for every $i$ there are fewer than $s_i/2000$ bad times $b$.

Fix $i,b$. Bin the possible $a$ by
$k=\lfloor(a-b/2)/w\rfloor$ with $w=\lfloor\sqrt{t_i}\rfloor$.
For a nonempty bin take $a_0$ to be its least admissible exponent.
To apply the family estimate across a *real* interval, introduce an
independent $U$ uniform on $[0,1]$. Write
$$
          3^{a_0}(n-U)/2^b=x+\omega,\qquad
          x\in\mathbb Z,\quad 0\le\omega<1.
$$
The left side is uniform on an interval of length
$N2^{-(b-\alpha a_0)}\ge2^{(1-\delta)s_i}$. Given $\omega$,
$x$ is uniform on the consecutive integers in the section, so its
low $t_i$ bits have mass at most twice the unbiased mass at each
residue for large $L$. Every tested starting state in this bin equals
$$
             3^{a-a_0}(x+\omega)+Z+2^{-r}U.
$$
Its final offset is in $[0,D+1]$ since $r\ge0$. Test the full family
(2) consistent with $\omega$, including all such offsets making the
values integral. This family is fixed given $\omega$ and contains the
desired states for every $U$ in the original construction. No
independence of $U$ from $x$ after conditioning is needed.

Now $|d|\ge (|k|-1)_+ w$ in the bin, where $v_+=\max(v,0)$.
Use (3) with $C_1\ge C$ in (4). The probability of any bad
continuation in this bin is at most
$$
 O\left(e^{-10(E+i+1)}
         (1+(|k|-1)_+ w/\sqrt L)^{-10}\right).
$$
Summing over $k$ costs a factor $O(\sqrt{L/s_i})$ in front of the
exponential. The expected number of bad times in band $i$ is therefore
$O(L\sqrt{L/s_i}\exp(-10(E+i)))$. Use Markov's inequality, sum over
$i$ using $L/s_i=(1-\delta)^{-i}$, and include the probability of
a bad $(0,0)$ separately. This proves the claim.

## 3. Applying the tests along a path

Assume the claim's good event. Put $\kappa=1+\alpha c_0$, so
$$
                    a+b=c_0 r-\kappa d.
$$
Suppose a path to 1 with at most $E$ exceptions has length less than
$$
                   c_0 L-(\kappa K+c_0)T \tag{5}
$$
for a large absolute $K$ to be chosen. We may assume this bound is
positive. Follow the path to the first **record** of $r$ with
$d\ge K T$, where a record is a strict new maximum, also including
the initial point. Such a record occurs by the first crossing of
$r\ge L-T$, since (5) forces $d>K T$ there and the terminal ratio
is at least $n$. Denote its gain by $r_*$, so $r_*\le L-T+1$.
Every earlier record with gain $r$ has fewer than $c_0(L-r)$
operations remaining by (5) and $d<K T$.

For each full band $[r_i,r_{i+1}]$ ending at or before $r_*$,
choose one record in the band with $Z\le D$ at a time $b$ for which
$(i,b)$ is not bad. Here is why such choices exist. At the first
passage to $r_i$, or at the initial point for $i=0$, the offset in
state coordinates is at most $c_0 L/3$ by the record property.
Fewer than $c_0 s_i$ operations remain. Mark first passages to every
even integer gain in
$$
       [r_i+\delta s_i/4,\ r_i+3\delta s_i/4].
$$
All lie strictly within the band for large $L$, since
$s_i\ge T-1\ge\sqrt L-1$. There are at least $\delta s_i/4-1$
such marks and their halving counts are distinct. The contribution
to $Z$ from the offset at the first passage to $r_i$ is at most
$(c_0L/3)2^{1-\delta s_i/4}<1$ at each mark.
Contributions from subsequent up steps sum over the marks to at most
$2c_0 s_i/3<6s_i$ by the same geometric estimate as in
[Section 2 of aggregation.md](aggregation.md#2-many-places-to-split-a-successful-word).
Thus fewer than $6s_i/(D-1)$ marks violate $Z\le D$. More than
$s_i/2000$ remain, so at least one is not bad.

Take the ordered list of the initial point, the chosen records and
the stopping record with gain $r_*$. For each consecutive pair, let
$i$ be the band of the earlier point, using $0$ at the initial point.
The increase in gain is at most $2\delta s_i$. If the saving $d$
increases, the increase in halving count is at most
$2\delta s_i/\beta<t_i$ by $r=\beta b+\alpha d$. Thus (4) bounds
this increase in saving. This argument uses only each segment's
total number of exceptions being at most $E$.

Let $P$ be the sum of the positive increases of $d$ over this list.
It starts at $d=0$ and ends at $d\ge K T$, so every $|d|$ on the
list is at most $P$. Summing (4) over the list, with only band zero
possibly used twice, gives
$$
 K\sqrt{LE}\le P
 \ll \sum_{i\ge0}\sqrt{s_i\left(E+i+1+\ln(1+P/\sqrt L)\right)}
 \ll \sqrt{L\left(E+\ln(1+P/\sqrt L)\right)} .
$$
The constants are independent of $K$. Using $\ln(1+u)\le u$
gives $P/\sqrt L=O(\sqrt E)$, a contradiction for sufficiently
large $K$. This proves the dyadic form of (1).

Finally $L_n=L+O(1)$ on this band. Enlarge $A$ to accommodate the
change, bounded $L$, and $E>L$ where the claimed length threshold
can be made nonpositive. Sum the dyadic counts up to $N$, using the
full final band at cost at most a factor two. This proves (1).
