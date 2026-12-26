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
