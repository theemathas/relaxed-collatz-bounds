# Bounding all offsets by the best available ratio

The result below uses the logarithmic-cost descent construction of
[the historical draft](../initial/Proof.md), Sections 1–3. In particular
it is subject to the same finite lemmas and upstream
[Proposition 1.2](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex).
It does not use the determinant or Subspace Theorem arguments.

For $n\ge1$ and $H\ge0$, put
$$
 M_H(n)=\max_{P}\ R(P),\qquad
 R(P)=2^b/3^a,\quad C(P)=R(P)y-n,
$$
where $P$ ranges over all legal paths starting at $n$ and ending at
any $y$ with any number $a$ of upward steps and $b\le H$ halvings.
The maximum exists since the empty word gives 1 and for fixed $b$ the
smallest attainable $a$ suffices. $C$ is nonnegative, does not change
under halving, and goes up by $R/3$ on the next upward step.

**Theorem.** There is an absolute constant $K$ such that **every** such
$P$ satisfies
$$
 C(P)\le K M_H(n).
$$
The trivial bound from summing the upward increments separately at each
halving count would have an extra factor $H+1$. The theorem even controls
paths that are very far from optimal.

In particular all paths attaining the maximum have endpoints in
$[n/M_H,n/M_H+K]$. Multiplicative progress alone characterizes short
solutions up to absolute constants. If $h(n)$ is the first $H$ with
$M_H(n)\ge n$, then
$$
 h(n)\ \le\ \tau(n)\ \le\
 (1+1/\log_2 3)h(n)+O(1).
$$
Indeed any solution has final ratio $\ge n$, and a maximizing word at
that threshold has bounded endpoint. Use qualitative reachability on
this finite set. The same conclusion with a different additive constant
holds on replacing the threshold by $c n$ for any fixed $0<c\le1$.

## Intervals of congruences from the draft

We first extract a property of the descent proof. For any positive $x$
we can make a word of ratio strictly greater than 2, ending after $T$
halvings, with the following additional data. The integer times
$0,\ldots,T$ are covered by $O(1)$ singletons and $O(1)$ intervals
$[s,t]$ with corresponding $e\in\mathbb Q$ and $q\ge0$ integral such
that
$$
 |e|=O(1),\qquad 3^q(x+e)\in 2^t\mathbb Z,\qquad
 2^s/3^q\gg1. \tag{1}
$$
All constants are absolute. These are comparison data and need not
describe prefixes of the final word.

Here are details to justify the extraction, since replacements in
Section 3 of the draft discard earlier paths. Start with large $x$.
Each descent consists of bounded-count operations except for its loops
at an endpoint
$$
 y=(x+d)3^a/2^s-1,\qquad
 1\le d\le5/2,\qquad .151\le 2^s/3^a<1.001.
$$
For a loop with $k=v_2(y+1)$ take interval $[s,s+k]$, $q=a$, $e=d$.
The identity $3^a(x+d)=2^s(y+1)$ gives (1). Following that loop,
one extra halving and bounded counts of local words take the halving
count to $B=s+k+O(1)$. If the path is replaced, the next count is
$h(A+j)+b$, where $A$ is the upward count at $B$, $j$ is bounded,
$h(i)=\lceil i\log_2 3\rceil$, and $b$ is bounded. Since $2^B/3^A$ is
between positive absolute constants, this is $B+O(1)$, including the
possibility of a small backward change. Any signed finishing suffix has
bounded counts as well. Thus the union of these recorded intervals,
plus boundedly many singletons, covers all times through the final
halving count regardless of replacements. The number of replacements
is uniformly bounded.

The final ratios of the descents are bounded above and uniformly
greater than 1, and their final offsets are bounded. Concatenate
boundedly many to exceed ratio 2. For an earlier concatenated portion
with counts $a_0,b_0$, ratio $r_0$ and offset $C_0$, shift an interval by
$b_0$ and change $(e,q)$ to $(C_0+r_0e,a_0+q)$. This preserves (1)
with possibly changed absolute constants. If a current value is bounded,
one may instead reach 1 and repeat $UDD$ at 1, each triple multiplying
the ratio by $4/3$. This has bounded counts and requires only singletons.
This proves the property.

## Proof of the offset bound

Induct on $H$, writing $M=M_H(n)$. Fix $K$ sufficiently large as specified
below, independently of $n$ and $H$. Let $b_0$ be the first halving budget
at which ratio $M/2$ or higher is attainable. Choose a realizing path
ending immediately after its $b_0$-th halving, or empty if $b_0=0$. Denote
its counts, ratio, offset and endpoint by $a_0,b_0,r_0,C_0,x$.
Every path up to the instant of halving $b_0$, inclusive, has offset
at most $KM/2$. For $b_0>0$ this follows from induction at $b_0-1$,
minimality of $b_0$, and invariance of the offset at the halving.
A path ending before that instant is covered by the same induction.
For $b_0=0$ take the instant to mean the start. In particular
$0\le C_0\le KM/2$.

Apply (1) to $x$. Necessarily $b_0+T>H$, since a larger ratio than $M$
would otherwise be attainable. Translate each interval by $b_0$ and
truncate at $H$, discarding empty intervals. Write $[S,B]$ for a
translated and truncated interval and
$$
 d=C_0+r_0 e,\qquad Q=a_0+q.
$$
For an absolute $D$ we have
$$
 -DM\le d\le KM/2+DM,\quad
 3^Q(n+d)\in2^B\mathbb Z,\quad
 2^S/3^Q\ge 2^{-D}M. \tag{2}
$$
Increase $D$ to an integer if necessary.

Now take **any** path and any of its prefixes with counts $a,b$,
ratio $R$ and offset $C$ satisfying
$$
 S+D\le b\le B,\qquad 3KM/4\le C\le KM.
$$
Since $R\le M$, (2) forces $a\ge Q$. Consequently
$$
 z=(C-d)3^a/2^b
$$
is an integer, obtained by subtracting $(n+d)3^a/2^b$ from the actual
endpoint. For $K>4(D+1)$ it satisfies $M/R<z\le 2KM/R$.
By the draft's quadratic bound, $z$ can reach 1 in at most
$A(\log(2KM/R))^2$ steps for an absolute $A$ independent of $K$.
That word has ratio at least $z$. If it uses at most $B-b$ halvings,
it lifts to the actual endpoint because the subtracted difference is
divisible by $2^{B-b}$. The lifted concatenation would have ratio
$\ge Rz>M$, impossible. Therefore
$$
 R/M\le \min\{1,2K\exp(-\sqrt{(B-b)/A})\}. \tag{3}
$$

If some path first crosses $KM$, consider the stretch beginning at its
first crossing of $3KM/4$ and ending at that crossing of $KM$. The first
overshoot is at most $M/3$. At each fixed halving count the sum of all
upward increments in the stretch is at most half the ratio just before
the first of those increments, by a geometric series. For the boundedly
many singletons and first $D$ times of each interval, use $M/2$.
For the other times, sum (3), obtaining $O(M(1+\log^2 K))$ in total.
For example the decreasing summand can be summed by integration after
splitting at $A\log^2(2K)$. The implied constants are independent of
$K$. Taking $K$ sufficiently large gives less than $KM/4$ even with
the overshoot, a contradiction. This argument also handles the base
$H=0$. The induction proves the theorem.
