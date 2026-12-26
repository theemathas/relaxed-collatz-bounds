# A Brownian last-passage limit with a fixed number of exceptions

This concerns the **finite halving problem** on unbiased binary inputs.
The limit is a reflected system of Brownian motions. It does not
assert convergence of ordinary Collatz or a limit law for the time to
reach 1 with a fixed number of exceptions.

We use the [one-exception policy](one-exception.md), the
[pair coalescence bound](merge.md), the
[finite family estimate](aggregation.md) and the
[decorrelation bound away from ties](bracket.md).
These inputs are independent of the upstream covering. All arguments
are outside Lean.

## 1. Statement

Let $n$ be the halving horizon. Start with a nonempty family
$$
  Y_i=3^{a_i}(x+\omega)+Z_i,\qquad
  0\le Z_i\le D,\quad 3^{a_i}\omega+Z_i\in\mathbb Z,
  \quad \max a_i-\min a_i\le\sqrt n,                           \tag{1}
$$
where $D$ is fixed, $a_i$ are nonnegative integers, $0\le\omega<1$,
and $x$ has unbiased binary digits exposed lowest first.
All other data are deterministic but can vary with $n$. One can
always use positive representatives of $x$ modulo $2^n$.
At $j=0,\ldots,n$ put
$$
 P_e(j)=\min_i a_i+j/2-
 \min\{a_i+A:\text{from }Y_i\text{ use }A\text{ ups and }
                        j\text{ halvings with at most }e\text{ exceptions}\}.
$$
At $j=0$ use the empty word. Otherwise end immediately at the last
halving. Thus the initial exponents count for comparing paths, and
$P_e(0)=0$. In the singleton case $a_i=\omega=Z_i=0$, $P_e(j)$ is
the maximal saving in upward count relative to $j/2$.

Take independent standard Brownian motions $B_0,B_1,\ldots$ and define
$$
 \begin{aligned}
 G_0(t)&=B_0(t),\\
 G_e(t)&=B_e(t)+\max_{0\le s\le t}
                       \big(G_{e-1}(s)-B_e(s)\big),\qquad e\ge1.
 \end{aligned}                                                \tag{2}
$$
Unrolling this recursion gives Brownian last passage over $e+1$ lines.

**Theorem.** For every fixed integer $k\ge0$, jointly for
$0\le e\le k$,
$$
             \frac{2P_e(\lfloor nt\rfloor)}{\sqrt n}
                    \ \Longrightarrow\ G_e(t)
                   \qquad(0\le t\le1).                        \tag{3}
$$
Use linear interpolation and weak convergence on continuous paths
with the uniform norm. At any fixed time all positive absolute moments
converge too. The statement holds along any choices of families (1).

The key issue is that at a tie two minimizing histories can have
different current states. Taking their better next step creates drift.
We prove that all macroscopic drift arises at contacts between
successive exception budgets. Tracking a single minimizing word
through the whole horizon would not justify this assertion.

## 2. Martingales and bounds on histories

Use the filtration $\mathcal F_j$ of the first $j$ bits of $x$.
The attainable states after $j$ halvings, with their counts and
exception charges, are known as affine functions of the fresh
integer part $x'$ in $x=x_0+2^j x'$ with $0\le x_0<2^j$. In fact
every state has the form
$$
      3^{a}(x'+\omega')+Z,\qquad \omega'=(x_0+\omega)/2^j,       \tag{4}
$$
where $a$ includes the initial exponent and $Z=(Z_i+C)/R\ge0$
using the path's actual ratio $R$ and offset $C$. The common
fractional part $\omega'$ is known. States with the same $a,Z$
will agree thereafter under ordinary continuation.

Fix a minimizing representative at each $j,e$ using only $\mathcal F_j$.
Every $P_e$ increment is $+1/2$ or $-1/2$, since the minimum number
of ups can only increase by zero or one. The former increment occurs
exactly when some minimizer is even. If the parities of all current
minimizers agree the increment is conditionally fair. Otherwise it is
$+1/2$ deterministically. The latter case is known before revealing
the next bit, since all slopes in (4) are odd. Therefore
$$
                         P_e=M_e+L_e,
$$
where $M_e$ is a martingale with increments bounded by $1/2$ and
$L_e$ is nondecreasing, predictable, and increases by $1/2$ precisely
in the deterministic case. Both start at zero.

The upper tail of $P_e(n)/\sqrt n$ is bounded by
[aggregation, (5)](aggregation.md#3-the-tail-estimate-for-all-exception-counts)
with family constant enlarged if needed. For the lower tail use an
ordinary continuation from any minimal initial exponent. Its parity
bits are independent and fair because the current multiplier is
always odd. Thus, with constants allowed to depend on $D,k$,
$$
 \mathbb E L_e(n)=\mathbb E P_e(n)=O(\sqrt n),
 \qquad \mathbb E\max_{j\le n}|P_e(j)|=O(\sqrt n).              \tag{5}
$$
The second estimate uses the martingale maximal bound and monotonicity
of $L_e$. The same reasoning bounds all fixed positive moments of
$\max_{j\le n}|P_e(j)|/\sqrt n$, since $L_e(n)=P_e(n)-M_e(n)$.

We will use a high probability event $\mathcal G$ on which all
histories simultaneously satisfy, on every nonempty subinterval of
$l$ halving steps, and at every prefix respectively,
$$
  |A_{\rm sub}-l/2|\le C_k\sqrt{l\ln n}+2k,\qquad Z\le n^{D_*} .   \tag{6}
$$
Here $D_*$ is a sufficiently large fixed constant. To prove this, prescribe the numbers of exceptions
in the segments ending at successive halvings. There are
$\binom{n+k}{k}$ choices and $O_D(\sqrt n)$ possible starts, after
discarding duplicates. Each prescribed trajectory takes $p+2m$ ups
in a segment with $m$ exceptions when its entering parity is $p$,
and the $p$'s are independent fair bits. Hoeffding's bound and the
union bound give the first estimate. The offset in (4) updates by
$$
        Z\longmapsto 9^m (3^p Z+p)/2+(9^m-1)/4.
$$
Its conditional mean is $9^m Z+O(9^m)$, so its expectation is
$O_D(9^k(n+1))$ at every deterministic time. Markov's inequality
and the same union bound give the second estimate. Constants can
be chosen so $\Pr(\mathcal G^c)=O_{D,k}(n^{-10})$.
The first estimate in (6) bounds the absolute increment of each
$P_e$ over the same intervals as well, by minimizing over histories
or continuing a current minimizer.

## 3. A joint Brownian limit for the martingales

The diagonal predictable brackets differ from $j/4$ by $L_e(j)/2$,
hence by $o_P(n)$ uniformly by (5). We will show the off-diagonal
brackets are $o_P(n)$ uniformly as well.

### Few observations at near contacts

Use blocks of $m=\lfloor n^{4/5}\rfloor$ steps with deterministic
starting times $j\in m\mathbb Z$, ignoring an incomplete last block.
For $1\le e\le k$ and small fixed $\epsilon>0$, the expected fraction
of these starting times at which
$$
                     P_e(j)-P_{e-1}(j)\le\epsilon\sqrt n        \tag{7}
$$
is $O_k(\epsilon)+o(1)$, allowing dependence on $D$ here and below.

Indeed take $h=\lceil C\epsilon^2 n\rceil$ with $C$ sufficiently large
and $\epsilon$ small enough that $h<n$. From a minimizer for $e-1$
at $j$ a fresh one-exception policy through $h$ halvings saves
at least $2\epsilon\sqrt n$ in conditional expectation relative to
$h/2$. This uses [the one-exception lemma](one-exception.md) with
parameter $\lfloor\sqrt{h/340}\rfloor$ and ordinary extension. Thus
at $j\le n-h$ satisfying (7),
$$
   \mathbb E[L_e(j+h)-L_e(j)\mid\mathcal F_j]\ge\epsilon\sqrt n.
$$
Each increment is counted at most $1+h/m$ times. Summing and using
(5), then including the final $h$ time units, proves the assertion.
For $f<e$ this bounds the fraction at which $P_e-P_f$ is small as
well by monotonicity in $e$.

### Decorrelation on one block

Write $\Delta M_e$ for the martingale increment on a block starting
at $j$ and $X_e$ for the centered saving over its $m$ steps by simply
continuing the selected $e$ minimizer **ordinarily**. Then
$\Delta P_e\ge X_e$, and $\mathbb E[X_e\mid\mathcal F_j]=0$, so
$$
   \mathbb E|\Delta M_e-X_e|\le 2\mathbb E\Delta L_e .
$$
Both $\Delta M_e$ and $X_e$ have absolute value at most
$C\sqrt{m\ln n}$ except with probability $O(n^{-10})$ by the
bounded-increment martingale inequality. They are deterministically
bounded by $m$. Therefore for $e>f$, summing over all blocks and
using (5),
$$
 \sum_j\mathbb E|\Delta M_e\Delta M_f-X_eX_f|
             \ll\sqrt{mn\ln n}+o(1)=o(n).                      \tag{8}
$$

When the current exponents of the representatives differ by between
$\epsilon\sqrt n$ and $K\sqrt n$ for fixed $K$, and their offsets in
(4) are bounded by $n^{D_*}$, [the separated-pair estimate](bracket.md)
gives
$$
             |\mathbb E[X_eX_f\mid\mathcal F_j]|=o(m)
$$
uniformly. This uses only the conditions measurable at $j$. In
all cases the bound $m/4$ follows from the two marginal variances.
The exponent difference is exactly $P_e(j)-P_f(j)$. The expected
fraction of blocks failing those conditions is
$O(\epsilon+1/K)+o(1)$ by (5), (6), and (7).
Letting $n$ grow and then taking $\epsilon$ small and $K$ large,
(8) yields
$$
 \sum_j\mathbb E\left|
    \mathbb E[\Delta M_e\Delta M_f\mid\mathcal F_j]\right|=o(n).
$$

These inner expectations are also the conditional expectations of
the sums of predictable cross-bracket increments over their blocks
by martingale orthogonality. The differences between those block
sums and their conditional expectations are martingale differences
bounded by $O(m)$ with total second moment $O(nm)=o(n^2)$. The
martingale maximal inequality, allowing $O(m)$ for an incomplete
block, now bounds the whole cross-bracket uniformly by $o_P(n)$.

### Passage to Brownian motions

For completeness, these bracket estimates give joint convergence
of the linearly interpolated $2M_e/\sqrt n$ to independent standard
Brownian motions as follows. For any fixed linear combination of
increments on finitely many time intervals let $X_j$ be the
corresponding martingale differences with the scaling included.
They are $O(n^{-1/2})$. The sum of their conditional variances
$v_j$ converges in probability to the deterministic variance $v$
of the corresponding Brownian combination, and is bounded.
Taylor expansion gives
$$
 \mathbb E[\exp(\mathrm{i} X_j+v_j/2)\mid\mathcal F_{j-1}]
                 =1+O(n^{-3/2}).
$$
The partial products have bounded absolute value, so telescoping
gives $\mathbb E\exp(\mathrm{i}\sum_j X_j)\to\exp(-v/2)$.
These characteristic functions give the finite-dimensional convergence.
For tightness, divide into intervals of length at most
$\lceil\delta n\rceil$ and apply the two-sided maximal exponential
bound for bounded martingale differences on each. The probability
of an oscillation larger than any fixed $\epsilon$ on the rescaled
intervals is $O_k(\delta^{-1}\exp(-c\epsilon^2/\delta))$ as $n$
grows, tending to zero with $\delta$. This gives the asserted
functional convergence.

## 4. Identifying the reflection

Use a new block size $h=\lfloor n/(\ln n)^3\rfloor$ for large $n$,
including the last possibly incomplete block. By (6), the oscillations
of every history's saving on every interval of length at most $3h$
are $o(\sqrt n)$ on $\mathcal G$, uniformly. The same holds for $P_e$.
By the martingale maximal bounds, the oscillations of $L_e=P_e-M_e$
within blocks are also $o_P(\sqrt n)$ uniformly.

Fix $e$ and $\epsilon>0$. Call a block starting at $j\ge 2h$
interior if either $e=0$, or $e>0$ and
$$
                  P_e(j)-P_{e-1}(j)>\epsilon\sqrt n .
$$
This event is $\mathcal F_j$-measurable. We show
$$
        \mathbb E\sum_{\text{interior blocks}}\Delta L_e
                              =o(\sqrt n).                     \tag{9}
$$
On $\mathcal G$, any minimizing history at the end of such a block
had **no exception** since time $j-2h$. Otherwise its prefix at
$j-2h$ was a candidate for budget $e-1$ and its saving could not
have caught up with $P_e$, by the oscillation bound on $[j-2h,j+h]$.
For $e=0$ this conclusion holds automatically.

### Counting old states

At $j$ consider the distinct states (4), keeping the initial exponents
in the count, attainable with at most $e$ exceptions and no exception
after $j-2h$. Let $N_j$ be their number. Write $\mathcal G_j$ for
(6) restricted to times through $j$ and all histories through that
time, a condition in $\mathcal F_j$ implied by $\mathcal G$. We claim
$$
               \mathbb E[1_{\mathcal G_j}N_j]
                          =O((\ln n)^2).                        \tag{10}
$$

Each such history on $\mathcal G_j$ has local gain at least $h/5$
on $[j-2h,j-h]$, by (6) and $1-\alpha/2>1/5$. As in
[the record cuts](aggregation.md#2-many-places-to-split-a-successful-word),
use first passages to local even integer gains in $[h/20,h/10]$.
The contribution of the entering offset $Z\le n^{D_*}$ to (4)
at these marks is at most $n^{D_*}2^{-h/20}<1$. The sum over marks of
the new offset contributions is at most $2h/3$, since the motion is
ordinary. Thus at least $h/100$ distinct times in this interval have
$Z\le200$ on the history.

For each deterministic cut $l\in[j-2h,j-h]$ consider **all** states
(4) at that time with $0\le Z\le200$ and with exponents in
$$
     \min_i a_i+l/2+[-C\sqrt{n\ln n},C\sqrt{n\ln n}],
$$
restricted to nonnegative integers. Take $C$ large enough to include
every exponent on $\mathcal G_j$ by (1) and (6). These candidate states
are known from $\mathcal F_l$. Conditional on those bits, the expected
number of distinct states they produce at $j$ by ordinary continuation
is $O(1+\sqrt{n\ln n/h})$. Indeed there are $O(\sqrt{n\ln n})$ states
because at each exponent the offsets lie in a bounded interval and
differ by integers. Sort by exponent. Count one plus the adjacent
pairs not coalesced by $j$, and use [the pair estimate](merge.md#survival-of-a-pair-with-different-initial-counts)
with the sum of the exponent gaps bounded by $O(\sqrt{n\ln n})$.

Each state counted by $N_j$ on $\mathcal G_j$ is thus represented
at least $h/100$ times in the lists of distinct outputs, by following
one of its histories. Summing the estimates over $l$ proves (10).
No conditioning on future success of a cut was used.

### Proof of (9)

Compare the ordinary continuation of the selected minimizing
representative at $j$ to those of the $N_j$ old states. At $j$ each
old state has exponent at least the representative's. For each pair
stop at the first tie of exponents within the block, including the
start. There can be no overtake without such a tie, since each
ordinary up count increases by zero or one at a time. At the tie,
if the offsets are at most $n^{D_*}$, the conditional probability
of failure to coalesce in $w=\lceil n^{1/3}\rceil$ further steps
is $O(n^{-1/12})$ by the pair estimate, taking
$0<s<1/(12(1+D_*))$. Extra bits can be supplied beyond the horizon.

Thus the probability on $\mathcal G$ of any overtake by more than
$w$ in the block is $O(n^{-1/12}(\ln n)^2)$ by (10).
Indeed the tie and the offset test are stopping-time conditions,
and before summing over pairs one can impose $\mathcal G_j$ at $j$.
If coalescence occurs in $w$ steps the lead cannot exceed $w$ even
before coalescence.

Let $X$ be the centered saving of the representative's ordinary
continuation through the block. Its mean conditional on $\mathcal F_j$
is zero. The expected contribution of this block to (9) equals
$$
 \mathbb E[1_{\{\text{interior}\}}(\Delta P_e-X)].
$$
The integrand is nonnegative. On $\mathcal G$ the winning history
comes from an old state on interior blocks, so the difference there
is at most $w$ except on the overtake event. Even then it is
$O(\sqrt{h\ln n}+k)$ by (6). Off $\mathcal G$ we may use $O(n)$.
Multiplying the expectation bound by $O((\ln n)^3)$ blocks proves
(9).

### Conclusion

For $e=0$ all but the first two blocks are interior. Their drift
together with the negligible initial oscillations gives
$\max_j L_0(j)=o_P(\sqrt n)$. For $e\ge1$, put
$$
 Q_e(j)=\max_{0\le l\le j}\big(P_{e-1}(l)-M_e(l)\big).
$$
Since $P_e\ge P_{e-1}$ and $L_e$ is nondecreasing, $L_e(j)\ge Q_e(j)$.
At the start $l$ of any noninterior block other than the first two,
$L_e(l)\le Q_e(l)+\epsilon\sqrt n$. Thus uniformly at every $j$, using
the most recent such block start if there was one,
$$
 L_e(j)\le Q_e(j)+\epsilon\sqrt n+o_P(\sqrt n)
$$
by (9) and the bound on within-block oscillations. Let $\epsilon$
tend to zero. The running maximum is continuous for the uniform norm,
so induction on $e$ and the joint martingale convergence give (2)–(3).
Linear interpolation does not affect this argument because all
single-step increments divided by $\sqrt n$ tend uniformly to zero.
The moment assertions follow from (5) and its higher moment version.
