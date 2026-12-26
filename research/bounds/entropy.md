# Rank compression on a dense geometric sample

## The Lean theorem

Let $L,G,M,N,s$ be natural numbers with $G\ge3$, $M,s>0$ and
$Ns\le M\le G$. Let $T,r$ be rationals with $2^L\le T\le2^{L+1}$
and $1\le r\le3$. Suppose $2^L$ words of signed integer digits
$|a_i|\le P=2^G$ on $0\le i<N$ have sums $\sum_i a_i r^i$ pairwise
separated by at least $2^{-L}$. Write $U\subseteq\{0,\ldots,M-1\}$
with $s(M-|U|)\le M$. On $U$ suppose there are integers $W_i$ with
$|W_i-Tr^i|\le 2^{-100G}$.

Let $S$ be the space of rational vectors on $U$ satisfying every
relation $\sum_i \lambda_i x_i=0$ for which $\lambda$ is integral,
$|\lambda_i|\le 2^{10G}$ and $\sum_i \lambda_i W_i=0$. The Lean
[definition](../../Bounds/EntropySpace.lean) extends vectors by zero
off $U$. Then
$$
   Gs\dim S\le 2L+20Gs.
$$
See [Bounds.Entropy.compression](../../Bounds/Entropy.lean). The
[full-window theorem](../recurrence/stride.md) supplies the separation
input in the [sparse application](../../Bounds/SparseRank.lean).
The axiom audit of compression reports only propext, Classical.choice
and Quot.sound.

## Exact finite projections

Put $z_i=\lfloor TP^4r^i\rfloor$. The separated sums remain distinct
as integer sums against $z$, since scaling gives separation at least
$P^4$ and rounding costs at most $2NP<P^4$. For each such integer
sum choose its lexicographically first representation in the digit
box. On every subset $I$ of positions the restriction is first for
the partial sum as well, since an improvement there would improve
the entire word. Thus the partial integer sum determines those
coordinates.

[The finite Shearer lemma](../../Bounds/EntropyShearer.lean) says
that if each coordinate of a code $A$ is determined by at least $k$
observations $g_j$, then $|A|^k\le\prod_j |g_j(A)|$. Partition $A$
into fibers $A_b$ of one coordinate. For a determining observation,
the fractions $|g_j(A_b)|/|g_j(A)|$ sum to one over $b$. For $k>0$
average over $k$ such observations and choose a fiber with average
fraction at most $|A_b|/|A|$. By AM–GM the product of all fractions
is at most $(|A_b|/|A|)^k$, since the other observations can only
decrease in size. Induct on the remaining coordinates in that fiber.

Take the observations given by sums on
$I_j=\{0\le i<N:i+j\in U\}$, $0\le j<M$. Each coordinate occurs
at least $k=\max(0,|U|-N)$ times. Thus
[some translate](../../Bounds/EntropyProjection.lean) has a partial
sumset of size $J$ with $J^M\ge2^{Lk}$.

## From a projected sumset to small rank

Transfer the chosen digits to $U$, filling other positions with zero.
The number $J_0$ of distinct sums against $W$ satisfies
$$
 J\le J_0\big(2(2NP+1)+1\big)\le J_0 P^4.
$$
Indeed $z_i$ differs from $P^4 W_{i+j}/r^j$ by at most two. The
integer difference of each partial sum and the floor of the
corresponding scaled $W$ sum thus lies in $[-2NP-1,2NP+1]$.
See [the rounding argument](../../Bounds/EntropyRounding.lean).

Start with one word per distinct $W$ sum. The
[rank expansion](../../Bounds/EntropyRank.lean) multiplies this
number by $P$ per dimension of $S$. Pick $x\ne0$ in the current
space, choose $p$ maximizing $|x_p|$ and add $P^4 t$ to digit $p$
for $0\le t<P$. Continue on the subspace vanishing at $p$, which
loses at most one dimension. All previously added digits disappear
in the pairing with the current $x$. Thus before each addition the
pairing has magnitude at most $|U|P|x_p|$. If two enlarged words
have equal $W$ sums, their difference is a relation of height at
most $2(P+|U|P^5)\le P^{10}$, so their pairings with $x$ agree.
Since $P^4>2|U|P$, their added digits coincide and the original
words agree by induction.

Every $|W_i|$ is at most $2^LP^4$. Bounding the resulting integer
sums gives $J_0P^{\dim S}\le2^LP^{16}$. Combining the estimates gives
$$
  Lk+G(\dim S)M\le (L+20G)M.
$$
Use $s(M-k)\le2M$ to finish.

For $D=L/G$ the rank is $O(1+D/s)$. This argument does not show
invariance of $S$ after deleting the holes of a second translated
set. The [rank comparison problem](../recurrence/ranks.md) remains
open, and compression by itself does not improve worst-case path
length.

## The other direction via simultaneous rounding

Here the parameters are local to this section. Let $u=|U|$,
$W_i\in\mathbb Z$, $|W_i|\le H$ on $U$. Write $S_F=S(U,W,F)$
for the solution space using coefficient bound $2^F$. Let $V_D$
be the rational span of all integer vectors $v$ on $U$ for which
some rational $t\in[0,1]$ satisfies
$$
                 D |tW_i-v_i|\le u+2 \quad(i\in U).
$$
Assume
$$
 u2^F(u+2)<D,\quad KD\le2^G,\quad uKDH<M<2^{2K}.
$$
Then [close_ranks](../../Bounds/EntropyDual.lean) proves
$$
           \dim S_G\le\dim V_D\le\dim S_F,\qquad V_D\subseteq S_F.
$$
The inclusion follows by bounding the absolute value of each
integer pairing by a quantity strictly below one. When the endpoint
ranks agree, $V_D=S_F$ by [close_eq_of_stable](../../Bounds/EntropyDual.lean).

The reverse dimension inequality uses the following finite Fourier
argument, proved as [Dual.approximate](../../Bounds/EntropyDualKernel.lean).
If $y\in S_G$, some $t=j/M$ with $0\le j<M$ satisfies
$\operatorname{dist}(tW_i-y_i,\mathbb Z)<1/D$ simultaneously.
Sum over $j$ the squared modulus of
$$
    \left(\prod_{i\in U}\sum_{a=0}^{D-1}
          e^{2\pi\mathrm{i} a(jW_i/M-y_i)}\right)^K.
$$
Expanding and summing kills every frequency vector $b$ except those
with $b\cdot W\equiv0\bmod M$. Since $|b_i|\le KD$, each surviving
frequency satisfies $b\cdot W=0$, hence also $b\cdot y=0$. The sum
equals its value with $y=0$, at least $D^{2Ku}$ from $j=0$ alone.
If the approximation failed for every $j$, one factor would lose at
least a factor two for every $j$, contradicting $M<2^{2K}$.

Now if $x\in S_G$ annihilates $V_D$ and is nonzero, normalize
$\|x\|_\infty=u+1$. Apply approximation to $y=x/D$ to obtain
$\|x-D(tW-v)\|_\infty\le1$ with $v\in V_D$. As $W\in V_D$,
pairing with $x$ gives $(u+1)^2\le x\cdot x\le u(u+1)$, impossible.
This proves injectivity into the dual of $V_D$.

## Rank observed through jumps

Let $d=\dim V_D$. Consider a chain $a_0,\ldots,a_n\in U$ with edge
multipliers $p_i,q_i\in\mathbb N$ for $0\le i<n$, and put
$$
 J_i(v)=q_i v_{a_{i+1}}-p_i v_{a_i},\quad Q=\prod_i q_i,\quad P=\prod_i p_i.
$$
For instance, a geometric sample at ratio $p/q$ admits edges with
multipliers $p^{a_{i+1}-a_i},q^{a_{i+1}-a_i}$. Assume
$$
\begin{aligned}
 D|J_i(W)|+(p_i+q_i)(u+2)&\le Dh,\\
 |W_j|&\le T |W_{a_0}| \qquad(j\in U),\\
 (T+1)dA(u+2)&<D,\qquad u2^F(u+2)<D,\\
 (2dh+1)^d&<A,\qquad Q>dAH,\qquad \gcd(P,Q)=1 .
\end{aligned}
$$
Then the map $J$ on $V_D$ has **full rank $d$** by
[jump_rank](../../Bounds/EntropyJump.lean). In particular every
such chain has at least $d$ exceptional edges, where an edge counts
as exceptional if $J_i(W)\ne0$ or $(p_i+q_i)(u+2)\ge D$. The
preceding rank comparison then gives at least $\dim S_G$ such edges
under its additional hypotheses. This is [jump_count](../../Bounds/EntropyJump.lean).
An exceptional edge here is unrelated to applying $U(x)=3x+1$ to
an even integer.

To see the rank assertion, choose $d$ independent close roundings.
Each has integer jumps of magnitude at most $h$. If their jump
vectors have rank $r<d$, they are determined by $r$ coordinates.
The $A^d$ combinations with coefficients in $[0,A)$ have at most
$(2dAh+1)^r<A^d$ distinct jump vectors. Subtract a colliding
pair, as in [rank_from_short_tests](../../Bounds/EntropyJumpKernel.lean).
The resulting nonzero integer vector $v$ satisfies $J(v)=0$.
Consequently $Qv_{a_n}=Pv_{a_0}$, so $Q$ divides $v_{a_0}$.
Yet for some rational $t$,
$$
      |t|\le dA,\qquad D|tW_j-v_j|\le dA(u+2) \quad(j\in U).
$$
Hence $|v_{a_0}|<dAH+1\le Q$, forcing $v_{a_0}=0$. The ratio
bound and precision now give $|v_j|<1$ everywhere, a contradiction.

The dependence on **jump height** matters. If one edge crosses a
long cluster of missing indices, $\log h$ may already be comparable
to $\log D$. In that case the inequalities for $A$ can fail. The
rank theorem has no assumption on the arrangement of the other
edges but it does require the displayed inequalities.

## Deleting jumps and reducing scale

Assume now $W_i>0$ and $W_j\le T W_i$ throughout $U$. Keep the jump
and precision inequalities, dropping the requirements on $P,Q$ and
the lower bound for $A$. For any specified edge set $E$ and any
integer $R\ge0$, suppose
$$
     (2dAh+1)^{|E|}(RdA+1)<A^d.
$$
Then [sparse_prune](../../Bounds/EntropyPrune.lean) produces a positive
integer vector $Y$ on $U$ in $S_F$ and a rational $0<t\le dA$
satisfying
$$
\begin{gathered}
 Rt<1,\qquad D|tW_i-Y_i|\le dA(u+2),\\
 |J_j(Y)|\le dAh,\qquad J_j(Y)=0\quad(j\in E).
\end{gathered}
$$
All nonexceptional edges also remain exact. In particular $R=0$
allows any $d-1$ prescribed jumps to be deleted if $d>0$ and
$A>(2dh+1)^d$. The cost is a possible increase in the other jumps.
The proof counts only the jump coordinates in $E$ and one additional
bin, the floor of $R$ times the combined scale. Choose the sign
of the difference so $t\ge0$. An entry of $Y$ cannot be negative
by the precision inequality, and a zero would force the entire
combination to vanish by the same anchor argument as before.

A consequence at **shorter lengths** is
[jump_profile](../../Bounds/EntropyPrune.lean). If $P,Q$ are coprime,
$E$ contains all exceptional edges, $R>0$ and
$W_{a_0}+R\le RQ$, then necessarily
$$
          A^d\le (2dAh+1)^{|E|}(RdA+1).
$$
Otherwise the pruned vector would have $0<Y_{a_0}<Q$ and
$Q\mid Y_{a_0}$.

These theorems concern integer approximations. The construction
does not give a legal path from the original positive input, and a
rank lower bound above one is still needed to force any deletion.
All the Lean theorems here were checked with only propext,
Classical.choice and Quot.sound. Build the modules with
`lake build Bounds.Entropy Bounds.EntropyPrune`.
