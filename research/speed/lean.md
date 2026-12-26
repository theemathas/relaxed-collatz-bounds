# The exact speed theorem in Lean

For $b\ge1$, let $A_b(x)$ be the minimum number of ups needed to make
$b$ halvings, with arbitrary endpoint. The optimization includes all legal
words. Write $\log$ for the natural logarithm and put

$$
\mu=\inf_{b\ge1}2^{-b}\sum_{x=0}^{2^b-1} A_b(x)/b,\qquad
s_*=\frac{1+\mu}{\log 2-\mu\log 3}.
$$

For every $\epsilon>0$ and some positive $c,c'$ depending on $\epsilon$,
for all sufficiently large $N$,

$$
\begin{aligned}
\#\{1\le x<N:\tau(x)<(s_*-\epsilon)\log x\}&\le N^{1-c},\\
\#\{1\le x<N:\tau(x)>(s_*+\epsilon)\log x\}
 &\le N\exp(-c'\sqrt{\log N}).
\end{aligned}
$$

Consequently $\tau(x)/\log x$ tends to $s_*$ in natural density.
Both tails and the density limit are theorems in
[SpeedLimit.lean](../../Bounds/SpeedLimit.lean) under the names
**Bounds.Density.speed_tails** and **Bounds.Density.typical_speed**.
The definitions are in [DensityMean](../../Bounds/DensityMean.lean),
[DensityUpper](../../Bounds/DensityUpper.lean) and
[DensityRare](../../Bounds/DensityRare.lean). Zero is included in the
formal half-open tail counts. The density limit itself counts on $[1,N]$.
This proves the [earlier prediction](proof.md) by a different record
argument. The extra tilt in Section 2 below simplifies the proof of
the lower bound substantially.

## 1. A local estimate on unbiased bits

Work modulo a power of two large enough for the event in question.
For any fixed $b$, the allowed words through $b$ halvings are determined
by the lowest $b$ bits. Adding $2^b t$ to the input of such a word
adds $3^a t$ to its output, where $a$ counts the ups. Thus the unused
bits at the output are again uniform, for a word chosen using only
these $b$ bits.

We have $0\le A_b\le b$ and $\mu\le 1/2$. For $q>\mu$, choose a block
with mean up count per halving less than $q$. Concatenation gives
submultiplicativity of the exponential moments of $A_b$ at positive
parameters. Differentiating the moment for the chosen block at zero
and allowing for an incomplete final block gives
$\Pr(A_b>qb)\ll\exp(-c_q b)$.
Since $\mathbb E A_b\ge\mu b$, the lower tail below any $p<\mu$ tends
to zero by first using $q>\mu$ and then taking $q$ down to $\mu$.
For fixed $W$ and $0<p<\mu$, monotonicity of $A_j$ and a fixed mesh
in $j/n$ therefore give

$$
 \Pr(\exists j\in[n,W n]: A_j\le p j)=o(1).
$$

See [DensityExponential](../../Bounds/DensityExponential.lean) and
[LadderSpeedWindow](../../Bounds/LadderSpeedWindow.lean).
The mesh argument will be used after restarting. A small probability
without a rate is enough at that step.

## 2. First passages of a tilted score

Fix $0<p_0<p<\mu$, and let $c=1/p>2$. For a path with $b$ halvings
and at most $p_0 b$ ups, follow the score
$$
                 b' - \lceil c a'\rceil
$$
at all prefixes with counts $a',b'$. It can increase only by one,
on a halving. Its final value is at least $(1-cp_0)b-1$.
For each nonnegative integer level $i$ up to this value take the first
passage and write $f_i$ for the number of ups and
$B_i=i+\lceil c f_i\rceil$ for the number of halvings there.

At each such passage, the state is
$\lfloor3^{f_i}x/2^{B_i}\rfloor+l$ for an integer $0\le l\le4$.
Indeed an up whose input is at counts $a',b'$ with $r=f_i-a'\ge1$
contributes $3^{r-1}2^{b'-B_i}$ to the final affine offset.
The first passage property gives $B_i-b'\ge1+2r$, so summing the
geometric series suffices. A constant $f_i$ across $h$ further levels
forces divisibility of the state by $2^h$. A site where $f_i<f_{i+1}$
has next operation U. The formal construction is
[SpeedRecordVerified](../../Bounds/SpeedRecordVerified.lean) and its
imports.

At an active site $i\ge20$ with $f_i\ge14$ and state $y$, choose
any $u\le f_i-14$ and put
$$
 a=f_i-u,\qquad w(a)=\lfloor\log_2(72\cdot3^a)\rfloor+1,
 \qquad b_0=B_i-w(a).
$$
The [restart theorem](../../Bounds/Backward.lean) with
$S=2^{w(a)}/3^a\in[72,144]$ reaches $y$ or $3y+1$ by starting
within 14 positions below $\lfloor Sy\rfloor$ or
$\lfloor S(y+1/3)\rfloor$, respectively.
The alternative uses
one more up and joins immediately after the next U. Thus for every
later level $j$ there is an integer $z$ such that
$$
 \left|z-\lfloor 3^u x / 2^{b_0}\rfloor\right|\le1000,\qquad
 A_{B_j-b_0}(z)\le f_j-u .
$$
The bound on the shift is independent of $b$ and of the path. The
precise interface is [Marks](../../Bounds/SpeedRecord.lean).

## 3. Two families of tests

For fixed positive $B,R,d$, consider $m$ tests with an unknown
nondecreasing list of labels $u_i\in[0,Bm]$. A test at $i,u_i$ may use
all bits up through a window of length $w$ starting at a prescribed
$\ell(i,u_i)$. Suppose that at indices separated by at least $d$ the
windows are ordered and disjoint for any allowed labels. Given any
values of the first $\ell(i,u_i)$ bits, suppose each test succeeds
with probability at most $\epsilon$. For small enough $\epsilon$,
the chance that *some list* allows at least $m/R$ successes is
exponentially small in $m$. Encode the labels by the subset
$\{u_i+i:0\le i<m\}$ of $[0,(B+1)m)$. Union over those subsets and over
success sets. On a successful list choose a class modulo $d$ with at
least $m/(Rd)$ successes. Their conditional estimates multiply by
iteration. See [SpeedCount](../../Bounds/SpeedCount.lean). This permits
a path depending on the entire input.

Choose $B_0$ so that $B_0(1-cp_0)\ge2$, put $B=2B_0$, $C=\lceil c\rceil$,
$L=2C+4$. Take $H$ large, then $n=kH$ much larger, both fixed, and put
$m=\lfloor b/(B_0 n)\rfloor$. For large $b$ the available records
include all levels through $(m+L)n$, and every $f_i$ is at most $Bmn$.

* For the $mk$ short chunks of $H$ levels use labels
  $\lfloor f_{iH}/H\rfloor$. A chunk without any increase of the up
  count gives an $H$-bit divisibility test. Given the bits before the
  earliest possible test, union over the $H$ values of the up count and
  five shifts costs at most $5H2^{-H}$. The odd multiplier permutes
  the remaining residues. Test windows have length at most $(C+1)H$,
  and the spacing condition holds with $d=C+1$. Choosing $H$ large
  excludes a fraction $1/2$ of such chunks outside the required tail.
  See [LadderSpeedPure](../../Bounds/LadderSpeedPure.lean).

* Otherwise there are at least $mk/2$ active levels. Set $A=16HBL$.
  In at least $m/(8H)$ long chunks $[in,(i+1)n)$ there are at least
  $n/(8H)$ active levels $z\ge20$ with $f_z\ge14$, and
  $f_{(i+L)n}\le f_{in}+An$. Indeed the sum of these up-count
  differences over all chunks is at most $LBmn$. Very few active sites
  are too early. See [SpeedCountBlocks](../../Bounds/SpeedCountBlocks.lean)
  for the exact bounds.

  Use labels $u_i=\lfloor\max(0,f_{in}-14)/n\rfloor$. For each of
  the indicated sites, restart with $u=n\lfloor(f_z-14)/n\rfloor$
  and end at $j=(i+L)n$. There are at most $A+2$ choices of $u/n$
  given $u_i$. For fixed $u$, $b_0=B_z-w(f_z-u)$ strictly increases
  with $z$ since the increment of $w$ is at most two. With
  $W=L+C(A+2)+10$, $\ell=\max(0,in+\lceil c u_i n\rceil-7)$ we have

  $$
  \ell\le b_0<\ell+Wn,\qquad n\le B_j-b_0\le Wn,\qquad
                        c(f_j-u)\le B_j-b_0.
  $$
  These follow from $14\le f_z-u\le2n$ and the growth cutoff.
  See [SpeedFrame](../../Bounds/SpeedFrame.lean).

  Each distinct $(u,b_0)$ therefore gives a success in the window
  estimate of Section 1 for one of a bounded set of shifts. Even given
  the first $\ell$ bits each test costs $o(1)$ since the unread bits
  after $b_0$ enter with the odd multiplier $3^u$. Thus the conditional
  expected number of successful pairs is $o(n)$. Markov's inequality
  bounds the probability of the required number of successes by $o(1)$.
  These chunk tests use windows of length $2Wn$ starting at $\ell$,
  so the spacing condition holds with $d=2W+7$. Apply the list bound
  with $R=8H$ after fixing a sufficiently large $n$. See
  [SpeedTest](../../Bounds/SpeedTest.lean) and
  [SpeedActive](../../Bounds/SpeedActive.lean).

Since $m$ is linear in $b$, this gives $\Pr(A_b\le p_0 b)\le e^{-c' b}$
for large $b$. Extra bits for the tests do not affect this probability
because $A_b$ itself is periodic. The proofs are
[SpeedTilt](../../Bounds/SpeedTilt.lean) and
[SpeedLimit](../../Bounds/SpeedLimit.lean).

## 4. Returning to actual integers

The general [lower transfer](../../Bounds/DensityLower.lean) counts all
possible visits to bad states at records, including all counts through
a prescribed length cutoff. A fixed positive fraction of $\log N$ bits
can be tested while the state is sufficiently large. The dyadic
exponential bound then gives a power saving, absorbing polynomial
losses in $\log N$. Use $p_0$ just below $\mu$.
For the [upper transfer](../../Bounds/DensityUpper.lean), take the up
rate just above $\mu$, repeat good blocks with $h$ proportional to
$\sqrt{\log N}$, and use the uniform quadratic bound when a bounded
multiple of $2^h$ is reached. Choosing the proportionality constant
small makes the suffix fit any prescribed positive tolerance.

## Audit

After [setup](../../LEAN.md), build **Bounds.SpeedLimit**. The proof of
the lower tail uses the restart certificate, the upper tail uses the
quadratic path certificates. These use native evaluation. The rate
formula uses the exact infimum, independently of any numerical
estimate. The results do not imply convergence in the ordinary Collatz
problem or a uniform logarithmic bound in the relaxed problem.
