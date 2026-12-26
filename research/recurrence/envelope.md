# A bounded-digit recurrence equivalent to the path-length problem

This is a variant of the auxiliary recurrence in
[Section 8 of the historical draft](../initial/Proof.md). The digits
are more complicated, but the total valuation cost now measures the
shortest path **in both directions**, up to an additive constant after
a linear rescaling. There is no claim that the original one-digit
recurrence suffices, or that this new one is efficient to compute.

The main point is a spacing theorem for the largest attainable value
of $C+R$ at a given halving count. Existence and the quantitative
parts below use [the offset theorem](offset.md), its proof's shadow
intervals, and hence the same hypotheses as that note. This argument
is outside Lean.

## 1. The envelope and its exact arithmetic test

Use the notation $R=2^b/3^a$, $Ry=n+C$ for paths starting at the
positive integer $n$. Define
$$
 D_b=\max(C+R)
$$
over paths with **exactly** $b$ halvings, and keep writing $M_b$ for
the maximum $R$ with **at most** $b$ halvings. Here $D_b$ denotes a
number, unrelated to the letter for a halving and slightly different
from the infimum over fully safe rationals in [safety.md](safety.md).

An upward step reduces $C+R$ by $R/3$, so a maximizing word can end
immediately after its last halving. Appending $D$ at an even endpoint,
or $UD$ at an odd one, never reduces $C+R$. Thus $D_0=1$ and
$$
     M_b\le D_b\le (K+1)M_b,\qquad D_b\le D_{b+1}\le2D_b. \tag{1}
$$
For the last inequality note that the last halving at most doubles
$C+R$. We use $K$ from the offset theorem.

The maxima really exist. For a suffix with $k>0$ halvings that starts
with $m$ upward steps, its normalized value $C+R$, computed from
$(R,C)=(1,0)$, is at most
$$
 \tfrac12(1-3^{-m})+2^k 3^{-m}.
$$
Indeed the suffix after those upward steps has normalized value at
most $2^k$. An optimal suffix must have value at least 1 by the
extension rule just given. Every suffix of an optimal path is optimal
for the remaining halving count, since the contribution of its
normalized value to the full objective has a positive multiplier.
Consequently $m\le(k+1)/\log_2 3$ is sufficient at every stage.
Equivalently truncate the possible initial runs by this bound and
prove existence by induction on $b$. In particular a maximizing path
has at most $b(b+3)/2$ upward steps.

For a nonnegative integer $h$ and rational $z$ with denominator a power
of 3, define $T(h,z)$ to mean that starting at $-z$, all signed paths
with at most $h$ halvings stay at or below $-1$. Halving requires an
even numerator. This test has a finite arithmetic recursion.

* If $z<1$, return false.
* Otherwise, if $z$ is an integer or $h=0$, return true.
* Otherwise require $T(h,3z-1)$ and, if $z$ has even numerator,
  $T(h-1,z/2)$.

These rules follow by considering the first step. In lowest terms the
denominator exponent plus $h$ decreases at each call.

For **any** such $z$ satisfying $2^b\mid n+z$ in the odd-denominator
sense,
$$
                      T(b,z)\ \Longleftrightarrow\ z\ge D_b. \tag{2}
$$
Indeed exactly the same words through $b$ halvings work at both starts.
The signed output is $(C-z)/R$. Its being at most $-1$ means $C+R\le z$.
The maximum with at most $b$ halvings equals the one with exactly $b$.
Moreover $D_b$ itself satisfies the congruence, because
$n+D_b=R(y+1)$ for a maximizing word. Thus (2) gives a finite,
if costly, arithmetic rule for $D_b$. Take the least passing $z$ in
$[1,2^b]$ with that congruence and a denominator dividing
$3^{b(b+3)/2}$. The run bound guarantees that this list includes $D_b$.

## 2. A maximizing path need not have a very small ratio

**Theorem.** Among the paths attaining $D_b$, at least one has
$$
                         R\ge c M_b \tag{3}
$$
for an absolute $c>0$.

The analogous claim if one demands that **every prefix** of this path
has comparable ratio is not used. Nor is an additive error in the
objective allowed in (3).

### Interval data

Here is what we need from [the interval construction](offset.md#intervals-of-congruences-from-the-draft).
For any fixed $A>1$ and any starting point $x$, there is a path of
ratio greater than $A$ ending after $T_0$ halvings. The halving times
$0,\ldots,T_0$ are covered by boundedly many singletons and intervals
$[s,t]$, the bounds depending only on $A$. Each interval provides
$e\in\mathbb Z[1/3]$ and $q\ge0$ such that

* $3^q e$ is integral, $v_2(x+e)=t$, and $2^s/3^q\gg_A1$.
* For every $s\le j\le t$ there is a path from $x$ with exactly $j$
  halvings, $C+R=e$, and $R\gg_A1$.
* At $t+1$ there is a path with $C+R\ge e+c_A$ for some $c_A>0$.

For clarity these are intervals before truncating to any shorter
horizon. To see the last two properties, one recorded loop starts at
$y=(x+e)3^q/2^s-1$, and $t=s+v_2(y+1)$. Use the signed $-1$ loop
for **exactly** $j-s$ halvings from finite fact C of the draft. Its
ratio is bounded below, it lifts to $y$, and the translated path has
$C+R=e$. At $j=t$ the output is even by the exact valuation. One more
halving increases $C+R$ by the current ratio. These arguments apply to
discarded paths as well. Concatenating a fixed number of descents
preserves the statements by the affine composition rule. Bounded
inputs can use only singletons. This is the extraction in the offset
note, keeping the witnesses and exact valuations.

### Proof of (3)

Suppose there is a sequence of instances for which the largest ratio
among maximizers divided by $M=M_b$ tends to zero. On each instance
choose such a maximizer $P$ with the largest ratio. Write $r_j,C_j$
for its data immediately after halving $j$ (the start for $j=0$).
Thus $r_b=o(M)$ and $D_b=C_b+r_b$. For $j<b$ put
$g_j=C_{j+1}-C_j$. All upward steps between these two times contribute
a geometric series, so
$$
       0\le g_j\le r_j/2,\qquad
       r_j\le D_b-C_j=g_j+(D_b-C_{j+1}).
$$
The second inequality uses (1), or optimality of the suffix. In
particular
$$
       D_b-C_j\le 2(D_b-C_{j+1}). \tag{4}
$$
Hence a bounded number of backward steps preserves the estimate
$D_b-C_j=o(M)$, which holds at $j=b$.

Fix $A>4(K+1)$. Let $b_0$ be the first halving budget with
$M_{b_0}\ge M/A$. By the offset bound at $b_0-1$ and invariance of $C$
at halving, $C_{b_0}\le KM/A$ (zero for $b_0=0$). Choose a path of
ratio $r_0^*\ge M/A$ at exactly $b_0$, with offset $C_0^*$ and upward
count $a_0^*$. From its endpoint $x$ take the above interval data for
$A$. Their cover extends at least to $b$ in translated time, because
$r_0^* A\ge M$. Each translated interval $[S,T]$ with
$d=C_0^*+r_0^*e$, $Q=a_0^*+q$ has
$$
  v_2(n+d)=T,\quad 3^Q d\in\mathbb Z,\quad
  2^S/3^Q\gg_A M. \tag{5}
$$
For $S\le j\le T$ there is a path witnessing $C+R=d$ at $j$ with
$R\gg_A M$, and $D_{T+1}\ge d+c'_A M$.

We propagate $D_b-C_j=o(M)$ backwards across the whole cover.
Here is the interval step, with $B=\min(T,b)$. Suppose
$D_b-C_B=o(M)$. If $B<b$ then $D_b\ge d+c'_A M$, hence $C_B>d$ for
large instances. If $B=b$ the witness of value $d$ and ratio
$\gg_A M$ shows that $D_b>d$, since otherwise $P$ would have
$r_b\gg_A M$ by the tie-breaking choice. In either case
$$
                    C_B+r_B>d. \tag{6}
$$

By (5) and $R\le M$, every prefix of $P$ in $S+J\le j\le B$ has
upward count at least $Q$, for an absolute integer $J$ depending on
$A$. At time $j$ the number
$$
             z_j=(C_j-d)/r_j
$$
is then an integer. It is obtained from the actual endpoint by
subtracting an integer divisible by $2^{T-j}$. Hence it follows the
same steps as that endpoint through time $B$. By (6) it is nonnegative
at $B$, so it was nonnegative throughout this interval because
negative integers stay negative.

We claim for these $j$ that, with absolute constants,
$$
             r_j/M\ll \exp(-c_1\sqrt{B-j}). \tag{7}
$$
Indeed $0\le z_j\le KM/r_j$ since $d>0$. From $z_j$ one can reach 1
in $O((1+\log(M/r_j))^2)$ steps by the quadratic bound, using one
$U$ first if $z_j=0$. The resulting ratio is at least 1 for positive
$z_j$ and $1/3$ for zero. Appending $O(1+\log(M/r_j))$ copies of
$UDD$ at 1 gives ratio strictly above $M/r_j$. If the halving count
were at most $B-j$, this path would lift to the actual endpoint and
violate maximality of $M$. This proves (7).

By (4), $r_{B-l}=o(M)$ for each fixed $l\ge0$ in the interval.
Since the majorant (7) is summable over $B-j$, we have
$\sum_{S+J\le j<B}g_j=o(M)$. Equivalently bound the part a fixed
distance from $B$ first, then let that distance tend to infinity in
the majorant's tail. Using (4) for the first $J$ times gives
$D_b-C_S=o(M)$. If the interval has length less than $J$, (4)
suffices on its own.

To make the order of propagation explicit, start at $b$. With the
estimate established on $[j,b]$, take a covering piece containing
$j-1$ when $j>b_0$. If it is a singleton use (4). For an interval its
truncated right endpoint is at least $j-1$, so (4) gives the needed
estimate there, and the interval step extends the estimate to its
left endpoint. Since $C_j$ is nondecreasing this handles all intervening
times. Each piece need only be used once. If necessary pass to a
subsequence for the bounded number of piece choices and the two cases
$B<b$ and $B=b$. We obtain $D_b-C_{b_0}=o(M)$, contrary to $D_b\ge M$
and $C_{b_0}\le KM/A$. This proves (3).

## 3. Spacing and exact long runs

Write $q(d)$ for the least nonnegative integer $q$ with $3^qd$ integral.
From (1) and (3),
$$
 2^b/3^{q(D_b)}\gg D_b.
$$
Both $D_{b+1}$ and $D_b$ are congruent to $-n$ modulo $2^b$. A nonzero
difference has magnitude at least
$2^b/3^{\max(q(D_b),q(D_{b+1}))}$. Thus for some absolute $\eta>0$,
$$
        D_{b+1}=D_b
         \quad\text{or}\quad
        (1+\eta)D_b\le D_{b+1}\le 2D_b. \tag{8}
$$

A maximal constant run $D_s=\cdots=D_t=d$ always has
$t\le v_2(n+d)$, and
$$
       t=v_2(n+d) \quad\text{if } t-s\ge J_0 \tag{9}
$$
for an absolute $J_0$. Indeed $2^s/3^{q(d)}\gg d$. Once $t-s$ is
large enough every path with exactly $t$ halvings must therefore
have upward count at least $q(d)$ by $M_t\le d$. Its signed endpoint
from $-d$ is integral and at most $-1$ by (2). Consequently all signed
paths from $-d$ stay at most $-1$ forever. Then (2) forces $D_j\le d$
through $v_2(n+d)$, giving (9). In particular such a run produces a
fully safe rational in the sense of [safety.md](safety.md).

## 4. Recurrence and length formula

For $n\ge2$, list the positions $b_0<b_1<\dots$ of all strict
increases, meaning $D_{b_i+1}>D_{b_i}$, and write $d_i=D_{b_i}$.
The sequence is infinite by reachability and padding with $UDD$.
We have $d_0=1$ and $b_0=v_2(n+1)$ by (2) at $z=1$ and the
necessary congruence. Let
$$
 \begin{aligned}
 A_i&=\max_{0\le j\le i}
   \left\{q(d_j),q(d_{j+1}),
           \left\lceil\log_3(2^{b_j}/d_j)\right\rceil\right\},\\
 R_i&=2^{b_i}/3^{A_i},\qquad X_i=(n+d_i)/R_i,\qquad
 u_i=(d_{i+1}-d_i)/R_i .
 \end{aligned}
$$
These are deterministic rules, for example by (2), with no choice
of an unknown absolute constant in their evaluation. The baseline
$\log_3(2^{b_i}/d_i)$ is nonnegative and nondecreasing by (1).
The two denominator exponents in the maximum exceed the corresponding
baseline by at most a bounded amount by Section 3, using $d_{i+1}=
D_{b_i+1}$. Thus
$$
 R_i\asymp d_i,\qquad X_i\asymp 1+n/d_i,\qquad 1\le u_i\ll1.
$$
Integrality of $X_i,u_i$ follows from the congruences at $b_i$ and
the choice of $A_i$. With $k_i=b_{i+1}-b_i$, $p_i=A_{i+1}-A_i$,
the recurrence is
$$
 \boxed{
 X_{i+1}=3^{p_i}\frac{X_i+u_i}{2^{k_i}},\quad
 k_i\ge1,\quad k_i\le v_2(X_i+u_i),\quad
 p_i\ge0,\quad |k_i-p_i\log_2 3|=O(1).} \tag{10}
$$
Here $X_0=3^{A_0}(n+1)/2^{b_0}$. The formula follows by subtracting
the definitions. The valuation inequality is equality whenever
$k_i\ge J_0+1$ by (9). Individual $X_i$ need not decrease, but their
envelope $1+n/d_i$ contracts geometrically towards 1 by (8).

Let $j$ be the first index with $d_{j+1}\ge n$, so $j+1=\Theta(\log n)$
by (8). The first $b$ with $D_b\ge n$ is
$$
            B=b_0+1+\sum_{i<j} k_i.
$$
With $L=\log_2 n$ and $\alpha=\log_2 3$,
$$
   \boxed{\displaystyle \tau(n)=B+(B-L)/\alpha+O(1).} \tag{11}
$$
Indeed the first $h$ with $M_h\ge n$ satisfies $B\le h$. At $B$ we
have $M_B\ge n/(K+1)$, so a maximizing path for $M_B$ ends at a
bounded value by the offset bound. Reach 1 and pad a bounded number
of times, obtaining $h\le B+O(1)$. A realizing path for $M_h$ uses
$h$ halvings and at most $(h-L)/\alpha$ upward steps and ends at a
bounded value. Conversely any solution with $a,b$ has $b\ge h$ and
$2^b/3^a\le M_b\le 2^{b-h+1}n$ since each further halving can at most
double the maximum. This gives (11).

Thus bounding $\sum_{i<j} k_i$ by $O(\log n)$ in (10) is necessary
and sufficient for the uniform logarithmic bound. One can even sum
only the **exact** valuations with $k_i\ge J_0+1$ since the other
terms cost $O(j+1)$. The hard part remains bounding these long runs
jointly. This is not a reduction to the one-digit version. The
bounded integer digits and the schedules in (10) come from the
explicit signed tests in (2).
