# Conditioning optimal paths on arbitrary low bits

All statements below except those explicitly marked open have Lean proofs.
The main declarations are [Rejoin.rate and Rejoin.bias](../../Bounds/RejoinRate.lean).
These quantify the finite-horizon speed in [the dyadic limit theorem](lean.md).

Write $A_n(x)$ for the minimum number of ups needed for exactly $n$ halvings,
with arbitrary endpoint. It depends on $x\bmod 2^n$. Let
$\mu=\inf_{n>0}\mathbb E A_n/n$ on uniform low bits.

**Power rate.** There are absolute $K,\delta>0$ such that for all $n\ge1$,
all $i\ge0$ and every $0\le d<2^i$, for $X$ uniform on $0\le X<2^n$,
$$
\left|\mathbb E\big[A_{i+n}(d+2^i X)-A_i(d)\big]-\mu n\right|
 \le K n^{1-\delta}.
$$
In particular $0\le\mathbb E A_n/n-\mu\le K n^{-\delta}$. There is
no claim of useful numerical constants. This is a power error in the
**mean number of ups at a prescribed halving count**. The all-input
bound on time to 1 remains $O(L^2/\log L)$ for $L=\log_2 x$.

**Comparison for rare events.** With the same notation and an absolute
$K'$, every integer $t\ge0$ satisfies
$$
\Pr(A_n(X)\le t)
 \le\Pr(A_{i+n}(d+2^i X)-A_i(d)\le t)
 \le K'(n+1)^2\Pr(A_n(X)\le t).
$$
The first inequality follows by concatenating an optimal prefix with
an optimum continuation. The odd lift multiplier permutes the fresh
bits. For the second see [Rejoin.polynomial](../../Bounds/RejoinPolynomial.lean).
This is useful even far in the lower tail. **Open here** is whether
the factor can be replaced by a constant. The mean theorem avoids
that issue by averaging over the split.

## 1. Isolating a crossing

For a fixed integer $x=d+2^i X$, put $A=A_i(x)$, $V=3^A x/2^i$,
and write $R(a,b)=2^b/3^a$. A [comparison](../../Bounds/RejoinGate.lean)
with parameters $n,t,E$ consists of $k\le n,p\le t,y$ such that
$$
 1\le R(p,k)\le2,\qquad V\le R(p,k)y\le V+E,\qquad
 A_{n-k}(y)\le t-p,\qquad p>0\Longrightarrow 3\nmid y.
$$
For $3^t\le 2^n$, existence of a word with $i+n$ halvings and at most
$A+t$ ups implies such a comparison with $E=E_0+2n$.
Indeed [Horizon.bound](../../Bounds/Horizon.lean) bounds every ratio
through the first $i$ halvings by an absolute multiple of $R(A,i)$.
Thus [offset_bound](../../Bounds/Offset.lean) gives a constant $E_0$
such that every state after $i$ halvings and $A+r$ ups lies between
$3^r V$ and $3^r(V+E_0)$. At zero, lift the word by adding $2^i$
to its input and subtract the exact output shift. Follow the selected
word to its first crossing of $R(A,i)$ at or after the split. The gain at
this crossing is at most twice the threshold. Each additional up
contributes at most two in the displayed normalization, giving the
linear error. For $3^t>2^n$ a fixed positive fraction already satisfy
$A_n\le t$ by [the ordinary comparison](../../Bounds/RejoinEasy.lean).

## 2. Recovering a test with all the skipped bits charged

Given a comparison, there are $s\le k$ and $\ell\le s+3$ with
$\lfloor s/2\rfloor\le\ell\le p$ and a state $z$ such that
$$
 A_{n-s}(z)\le t-\lfloor s/2\rfloor,\quad
 \left|z-3^\ell V/2^s\right|\le120E+15,\quad
 2^s\mid 2^{42}(\lfloor27V\rfloor+f),\qquad 0\le f<27E+2.
$$
Here are details of this step, which is important when a prescribed
target must be reached exactly.

* For $p<3$ take $s=k,\ell=p,z=y$. Otherwise start with $s=0,\ell=3$,
  so the remaining ratio $R'=R(p-\ell,k-s)$ lies in $[27,54]$.
  If at most 40 halvings remain, use the endpoint directly. Otherwise
  there are enough ups left to apply the [one-target test](../../Bounds/Backward.lean)
  at $R'\in[20,60]$. Unless $\lfloor R'y\rfloor\bmod1024$ belongs
  to $\{0,227,512\}$ there is a predecessor $z$ at most 14 below that
  floor with the prescribed counts.
* On failure increase $s$ by one, increasing $\ell$ by one exactly
  when $R'<40$. This keeps $R'$ in $[20,60]$. If the next test also
  fails, consecutive integer parts $N,N'$ satisfy $2N'=N$ or
  $2N'=3N$ according to the branch. Indeed the discrepancy allowed by
  flooring is at most two, and the three exceptional classes give
  only the equality in the relevant branch. Thus each such transition
  charges an additional power of two to the initial integer part.

* This proves the divisibility with slack 42 by induction. Replace
  $\lfloor27 R(p,k)y\rfloor$ by $\lfloor27V\rfloor+f$. In the final
  representation $1\le R'\le60$, so $3^\ell/2^s=R'/R(p,k)\le60$
  and $R(\ell,s)\le2$. The latter implies $\lfloor s/2\rfloor\le\ell$.
  See [RejoinSearch](../../Bounds/RejoinSearch.lean) and
  [RejoinPull](../../Bounds/RejoinPull.lean).

Now $V=3^A X+\text{constant}$. The congruence leaves at most $2^{42}$
choices for $X\bmod 2^s$. For each such choice, the residual multiplier
on the high bits is odd. At most $2(120E+15)+1$ integer shifts occur.
So for fixed $s,\ell,f$, the count of inputs is bounded by
$$
   2^{42}\big(2(120E+15)+1\big) L(n-s,t-\lfloor s/2\rfloor),
 \qquad L(n,t)=\#\{x<2^n:A_n(x)\le t\}.
$$
By concatenation, the last count is at most $2^{-\lfloor s/2\rfloor} L(n,t)$.
Indeed at least $2^{\lfloor s/2\rfloor}$ inputs can do $s$ halvings
using at most $\lfloor s/2\rfloor$ ups, by starting with sufficiently
many zero bits. Summing over all choices costs $O((1+E)^2)L(n,t)$.
See [count_dvd](../../Bounds/RejoinCount.lean),
[the geometric sum](../../Bounds/RejoinSum.lean) and
[measure](../../Bounds/RejoinMass.lean). This proves the polynomial
comparison with $E=E_0+2n$.

## 3. Averaging avoids the unproved constant bound

Write $Z_s=A_{i+s}(x)-A_i(x)-\mu s$, $g_s=\mathbb E A_s-\mu s$ and
$b_s=\mathbb E[(\mathbb E A_s-A_s)_+]$, with expectations in $g_s,b_s$
taken on fresh unbiased bits. Fix an integer $Q\ge1$, put $a=\lfloor n/Q\rfloor$.
The [averaged inequality](../../Bounds/RejoinAverage.lean) says that
for a constant $H_Q$ and all sufficiently large $n$, uniformly in $i,d$,
$$
 g_n-\mathbb E Z_n
 \le 10000\max_{0\le s\le a}\mathbb E[(g_s-Z_s)_+]
       + H_Q \max_{0\le s\le a} b_{n-s}+1.
$$
The first coefficient being independent of $Q$ matters for the
contraction.

1. With failure probability at most $1/n$, the extra up counts at
   $a,n$ are at most $5/9$ times their horizons. This follows by
   trying ordinary steps after a best prefix and counting the
   parities of the fresh bits ([RejoinSlow](../../Bounds/RejoinSlow.lean)).
   Each failure costs at most $n$.
2. Form the profile $P_s=R(A_{i+s}(x)-A_i(x),s)$. It starts at 1
   and can at most double in one step. For $r=\lfloor a/100\rfloor$
   and $0\le j<r$ choose the first $s_j$ with $P_{s_j}\ge 2^{2j+1}$.
   Both $P_a$ and $P_n$ reach $2^{2r}$ by $3^5<2^8$. The $s_j$ are
   distinct and $w_j=P_{s_j}$ grow by factors at least two.
3. On a *single* final optimum use successive crossings of
   $w_j R(A,i)$ after horizon $i$. A crossing after $i+k$ halvings
   has $P_k\ge w_j$, so $k\ge s_j$. The remaining displacement in
   the comparison based at $i+s_j$ is normalized by $w_j$. The
   contribution from earlier crossings therefore decreases by at
   least a factor two from one term to the next. New contributions
   cost at most two per up and a constant for rounding. The sum
   of the integer error bounds is at most $C n$ for an absolute $C$.
   See [LadderCrossSum](../../Bounds/LadderCrossSum.lean) and
   [RejoinLevels](../../Bounds/RejoinLevels.lean).
4. Consequently at least $(a+1)/10000$ different splits have a
   comparison with a common bound $E_Q$. See
   [RejoinSelect](../../Bounds/RejoinSelect.lean).
   At each, subadditivity bounds $g_n-Z_n$ by the initial positive
   deficit and the corresponding residual positive deficit.
   For a fixed $s$, counting the residual only when a comparison
   exists gives conditional expectation at most $O((1+E_Q)^2)b_{n-s}$.
   This follows from the layer formula for decreasing functions
   and Section 2. The residual estimate conditions only on the first
   $i+s$ bits. It does not require the event that $s$ was chosen to
   be measurable there. Sum the two nonnegative costs over **all**
   $s$ and divide by the lower bound on the number of good splits.
   See [RejoinFee](../../Bounds/RejoinFee.lean),
   [RejoinSplit](../../Bounds/RejoinSplit.lean) and
   [RejoinPoint](../../Bounds/RejoinPoint.lean).

## 4. From two averaged inequalities to the rate

The remainder uses the inequality for just two fixed choices of $Q$.
[The iteration](../../Bounds/BasinAveragedRate.lean) closes a
simultaneous induction for the conditional means and the unconditional
bias on scales $L^k$, with error of order $((1-\varepsilon)L)^k$
for fixed $L>1$ and fixed $0<\varepsilon<1/2$. Take
$\delta=-\log(1-\varepsilon)/\log L$ and round the scale upwards.
The exact hypotheses and discharge can be checked separately in
[the scheme](../../Bounds/BasinAveragedScheme.lean) and
[RejoinRate](../../Bounds/RejoinRate.lean). No hypothesis about the
unproved constant comparison enters this induction.
