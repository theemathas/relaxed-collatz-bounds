# A limiting speed for shortest relaxed paths

Here $\log_2$ is the binary logarithm and $\ln$ the natural one. Put
$\alpha=\log_2 3$. Each of $U(x)=3x+1$ and legal $D(x)=x/2$ costs
one operation. There is no restriction on exceptions.

## Result

Write $A_b(x)$ for the fewest upward operations needed to perform
$b$ halvings from $x$, with no condition on the endpoint. This depends
only on $x\bmod 2^b$. Define
$$
 \mu=\inf_{b\ge1}\frac{1}{b\,2^b}\sum_{x=1}^{2^b} A_b(x),\qquad
 c_*=\frac{1+\mu}{\ln2-\mu\ln3}.
$$

**Theorem.** For every $\epsilon>0$ there exist $c,c'>0$ such that
$$
\begin{aligned}
 \#\{2\le n\le N:\tau(n)<(c_*-\epsilon)\ln n\}&\ll_\epsilon N^{1-c},\\
 \#\{2\le n\le N:\tau(n)>(c_*+\epsilon)\ln n\}&\ll_\epsilon
                   N\exp(-c'\sqrt{\ln N}).
\end{aligned}                                                     \tag{1}
$$
In particular $\tau(n)/\ln n$ converges to $c_*$ in natural density.
The exact real constant is specified by finite optimization problems.
We have $4.4<c_*<5.469$ by the [lower](../audit/canonical.md) and
[upper](../audit/density.md) certificates and (1).

The main step is an exponential **lower** deviation bound for $A_b$
on unbiased binary inputs. A typical exponential upper bound follows
easily by repeating a short policy. This alone does not control the
minimum over all paths looking arbitrarily far ahead. A restart lemma
below allows a union over the unknown earlier operation counts at a
cost independent of the length of a block.

The proof uses the pinned [upstream Proposition 1.2](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex)
and the exact check [cover.cpp](cover.cpp). For the upper bound we also
use the uniform [quadratic theorem](../../LEAN.md). This probabilistic
proof is outside Lean.

## 1. The unbiased input model

All probability estimates in Sections 1–5 refer to uniform residues
to whatever finite power of two the experiment needs. One may sample
an indefinitely extendible sequence of independent unbiased bits, low
bit first. Equivalently take a uniform positive integer representative
at the greatest required precision. A legal prefix with $a$ ups and
$b$ halvings depends for legality only on the first $b$ bits, and
changing the input by $2^b t$ translates the endpoint by $3^a t$.
This follows step by step. We use the notation
$$
 R=2^b/3^a,\qquad r=\log_2 R=b-\alpha a,\qquad y=(x+C)/R .
$$
The offset $C$ starts at zero, stays fixed at a halving, and increases
by the preceding $R/3$ at each upward operation.

One always has $0\le A_b\le b$ by the ordinary policy. A minimizing
word through $b$ halvings can be chosen from the first $b$ bits,
breaking ties in a fixed order. Given those bits, the output is
uniform to any remaining precision by the odd multiplier $3^a$.
Thus $\mathbb E A_b$ is subadditive. Its quotient by $b$ tends
to $\mu$ by division into blocks of any fixed size. In fact for each
$p>\mu$,
$$
                \Pr(A_b>pb)\ll_p \exp(-c_p b).                 \tag{2}
$$
Choose a fixed block size with mean cost per halving below $p$.
The costs of successive individually optimized blocks are independent
bounded variables by the fresh-bit observation. Apply the exponential
Markov bound with a small fixed positive parameter, allowing the final
incomplete block its full length in ups.

Since the expectations converge and $0\le A_b/b\le1$, (2) implies
$A_b/b\to\mu$ in probability. The expectation of the positive part
above $\mu$ tends to zero, hence so does that of the negative part.
Also $\mu\le1/2$ by using just one halving. We will use
$$
 \Pr\left(\exists b\in[\gamma h,\Gamma h]:
                     A_b\le pb\right)=o(1)
       \quad(0<\gamma<\Gamma,\quad p<\mu) .                    \tag{3}
$$
Indeed $A_b$ is nondecreasing. For $p\ge0$ round $b$ down to a point
of a fixed finite mesh in $b/h$, using integer parts, fine enough
to keep the resulting upper ratio below some $p'<\mu$. For negative
$p$ the event is empty.

## 2. A choice of two nearby targets

**Restart lemma.** Let $y$ be a positive integer coprime to $3$.
Suppose $A,B\ge50$ are integers with $S=2^B/3^A\in[72,144]$.
At least one of the following holds for some $k\in\{0,\ldots,14\}$.

* From $\lfloor Sy\rfloor-k$ one can reach $y$ with counts $(A,B)$.
* From $\lfloor S(3y+1)/3\rfloor-k$ one can reach $3y+1$ with
  counts $(A+1,B)$.

**Proof.** Write $I_x$ for the offset windows of the upstream criterion,
that is $1/2$ plus its table at $x\bmod128$. These are closed intervals
or unions thereof. For $x$ modulo 1024 maintain sets $E_x$, starting
with $I_x$. At each round take the union with
$$
 \frac{1+E_{3x+1}}3
 \quad\text{and, if }x\text{ is even, with}\quad
 2(E_{x/2}\cap E_{x/2+512}).
$$
All indices are reduced modulo 1024 and right sides use the preceding
round. One may discard any portions. After $j$ rounds membership
$C\in E_x$ guarantees the following. From every positive input $w$ of
that residue there is a prefix with at most $j$ operations, ratio $s$,
offset $E$ and output $w'$ such that $C\in E+s I_{w'}$.
This is induction by prepending one operation, including the two
possible residues after halving. In particular $s\le2C$.

The finite check gives, at round 12,
$$
  [0,1]\subseteq \bigcup_{k=0}^{14} (E_{i-k}-k)
  \qquad\text{for }i\bmod1024\notin\{0,227,512\}.               \tag{4}
$$
Apply this to the integer part of $t=Sy$ or $t'=S(3y+1)/3$.
The two differ by $S/3\in[24,48]$ so the integer parts cannot both
be in the omitted classes. For the successful choice the starting
integer is positive, and the desired offset $C$ belongs to $E_x$
and is at most 15. The remaining ratio after the prefix is at least
$24/30>133/200$, at least two ups remain and both targets are units.
Upstream Proposition 1.2 applied to that remainder proves the lemma.

**Reproduction of (4).** From the repository root run

```sh
mkdir -p scratch
g++ -std=c++17 -O2 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all research/speed/cover.cpp -o scratch/cover
scratch/cover < "$RELAXED_COLLATZ_UPSTREAM/windows.txt"
```

The final two lines are `round 12, uncovered rows 3 0 227 512` and
`verified`. The checker clips to $[0,16]$, merges intersecting
closed intervals and discards components shorter than $1/1000$.
A common denominator $1000\cdot3^{12}$ suffices. It checks divisibility
before dividing, intersections advance the interval with the smaller
right endpoint (either at a tie), and the translated union is merged
before the final inclusion check. Even $100$ times this denominator
fits comfortably in signed 64-bit arithmetic. All stored interval
endpoints and intermediate translated or scaled ones have absolute
value below that bound.

## 3. Strict records

A record is a strict new maximum of $r$ along a path. Include the
start with $r=0$. Between successive records the number $a$ of ups
determines the number $b$ of halvings and the gain $g$:
$$
 b=\lfloor\alpha a\rfloor+1,\qquad
 g=b-\alpha a\in(0,1].
$$
Indeed the last operation crosses the old maximum by at most one.
Call such an interval **active** when $a\ge1$. It begins with an up.
The remaining intervals are single halvings.

Write $\delta=C/R$ at any record, so $y=x/2^r+\delta$ for original
input $x$. For the next record
$$
 \delta_{\rm next}=2^{-g}\delta+e,\qquad 0\le e\le a/3.         \tag{5}
$$
Before each up the relative ratio is at most one. In particular
given the record input and $a$ there are at most $1+a$ integer
choices for its output, even if there are many paths. Once the $b$
relevant bits have been exposed, this list can be taken to consist of
all integers in the indicated interval of length $a/3$ at the output.
Each is uniform to the remaining precision because it changes by
$3^a t$ for an input change $2^b t$.

**Few active intervals.** Fix $u>0$ and $v>0$. For sufficiently small
$\kappa>0$ depending on $u,v$, an unbiased input has probability
$O(e^{-c h})$ of allowing a record path of gain in $[uh,uh+2]$
with at most $v h$ ups and at most $\kappa h$ active intervals,
as $h\to\infty$ through positive integers.

Indeed fix the $k\le\kappa h$ positive up counts $a_i$ in order,
and the $k+1$ run lengths of single halvings before, between and after
the active intervals. Their sum $s$ is in $[uh-k,uh+2]$.
For each run of length $l$ the probability is $2^{-l}$, after which
the unexposed bits are again unbiased. At each active interval expose
the required bits without testing legality and use the list from (5).
Equivalently use conditional expectations for the count of surviving
branches, with no need for independence between branches. The upper
bound for the fixed prescription is $2^{-s}\prod_i(1+a_i)$.
For $k\ge1$ the product is at most $(1+vh/k)^k$. The up lists
number at most $\binom{\lfloor vh\rfloor}{k}$ by partial sums, and
the run lists at most $\binom{\lfloor uh+2\rfloor+k+1}{k+1}$
by allowing unused budget. The empty up list gives product one.
Using $\binom{n}{j}\le(en/j)^j$ and summing over $k$ costs at most
$\exp(O_{u,v}(\kappa\ln(1/\kappa))h+O_{u,v}(\ln h))$ besides
$2^{-(u-\kappa)h}$. This proves the estimate.

## 4. One block with coarsely specified starting counts

Write $v_*=\mu/(1-\alpha\mu)$, the critical number of ups per unit
of gain. Fix $0<v<v_*$, and choose $0<\eta<1/4$ with
$$
                     (v+2\eta)/(1-2\eta)<v_* .               \tag{6}
$$
Fix any $C_0\ge1$. Let $h$ be a sufficiently large fixed integer and $w=\lfloor\eta h\rfloor$.
Consider any proposed block of a path, from a record with
$r_s\in[jh,jh+1)$ to a later record with $r_e\in[(j+1)h,(j+1)h+1)$,
where $j\ge2$. Denote cumulative counts by $(a_s,b_s),(a_e,b_e)$.
Suppose only that
$$
 a_s\in[L,L+w),\qquad a_e-a_s\le vh,\qquad \delta_s\le C_0 h,       \tag{7}
$$
where $L$ is a known nonnegative multiple of $w$. Write
$$
 B_-=\lfloor jh+\alpha L\rfloor,\quad
 B_+=\lceil (j+1)h+1+\alpha(L+w+vh)\rceil.
$$

**Block estimate.** There is an event determined by the first $B_+$
bits of the original input $x$ that contains all such successes,
and whose conditional probability given **any** initial $B_-$ bits
is $o(1)$ as $h\to\infty$, uniformly in $j,L$. We do not require a
path chosen without knowledge of the remaining bits.

Stop at the first record of gain at least $\eta h$ from the starting
record. This piece exists since $h-1>\eta h$. First consider the case
of at most $\kappa h$ active intervals there, using Section 3 with
$u=\eta$. There are $O(h)$ options for $a_s$, at most two for $b_s$
given $a_s$, and $O(h)$ possible integer shifts of
$\lfloor3^{a_s}x/2^{b_s}\rfloor$ for the starting state by (7).
All are unbiased to remaining precision after conditioning on the
first $b_s\ge B_-$ bits. The estimate of Section 3 applies and the
polynomial loss is harmless. Only prescriptions fitting within
$B_+-b_s$ halvings need be tested. In using shifted starts in this
proof, tests depending only on residue classes can always use positive
representatives.

Otherwise the piece contains more than $\kappa h$ active intervals.
Choose an integer $J>4v/\kappa$ and retain only active intervals with
$a\le J$. There are at least $3\kappa h/4$ left. Their starting gains
$r$ are separated from one another by at least
$$
 \xi=\min_{1\le i\le J}(\lfloor\alpha i\rfloor+1-\alpha i)>0 .
$$
The sum of $\delta$ at the starts of these intervals is at most
$(C_0h+vh/3)/(1-2^{-\xi})$. Indeed each contribution in (5), including
the initial $\delta_s$, decays geometrically over the selected records
following it. Hence, with $D$ a sufficiently large constant depending
on the fixed parameters, at least $\kappa h/2$ selected starts have
$\delta\le D$. Discard those with $r<jh+10$ or with cumulative
$a<L+50$. These discard only $O(1)$ selected starts by separation
and the up counts.

For any remaining start let $y$ be its state and $(a,b)$ its
cumulative counts. It is a unit since some up has occurred, and
its next operation is $U$. Define
$$
 a_0=w\lfloor(a-50)/w\rfloor,\qquad
 b_0=\lfloor r+\alpha a_0-\log_2 72\rfloor,\qquad
 S=2^{b-b_0}/3^{a-a_0}.
$$
Then $a_0\ge L$, $B_-\le b_0<b$, $50\le a-a_0<50+w$,
$72\le S<144$, and $b-b_0\ge50$. By the restart lemma and
$$
 Sy=3^{a_0}x/2^{b_0}+S\delta,\qquad S(3y+1)/3=Sy+S/3 ,
$$
some integer of the form
$$
             z=\lfloor 3^{a_0}x/2^{b_0}\rfloor+l,\qquad
             |l|\le 144D+65                                      \tag{8}
$$
can join the original path either here or immediately after its next
up. In either case from $z$ to the block end the counts are exactly
$$
 A'=a_e-a_0\le vh+50+w,\qquad B'=b_e-b_0,\qquad
 B'-\alpha A'=r_e-r+\log_2 S\ge(1-\eta)h-2 .
$$
By (6), for fixed $p<\mu$ and $\Gamma<\infty$ chosen suitably, these
imply $A'/B'\le p$ and $h/2\le B'\le\Gamma h$ for large $h$.
For example the up-to-gain bound in (6) translates to an up-to-halving
bound by the increasing map $t\mapsto t/(1+\alpha t)$.

For each pair $(a_0,b_0)$ in these ranges test (3) for the bounded
list (8), with $b$ in (3) also restricted to $b\le B_+-b_0$.
These are tests of the first $B_+$ bits. Each pair has success
probability $o(1)$ even conditionally on the first $B_-$ bits, by
exposing the first $b_0$ bits and using the odd multiplier.
There are $O(1)$ choices for $a_0$ because it ranges in $[L,L+w+vh]$
in steps $w$, and $O(h)$ choices of $b_0$ for each. Each pair can
account for at most $1+1/\xi$ selected starts by separation of $r$.
So the required number of successful tests is $\gg h$, whereas the
conditional expectation is $o(h)$. Markov's inequality proves the
block estimate. It is important here to count many possible restart
times **on one successful path**.

## 5. Exponential lower deviations

Fix $0<p_0<\mu$ and write $v_0=p_0/(1-\alpha p_0)$. Choose
$v_0<v<v_*$ and use Section 4. We claim
$$
                    \Pr(A_b\le p_0 b)\ll e^{-c b}.              \tag{9}
$$
A witness path through $b$ halvings has final gain at least
$G=(1-\alpha p_0)b$ and at most $v_0G$ ups. Mark the first passage
to each gain $jh$ for $j=0,\ldots,m$ with $m=\lfloor G/h\rfloor$.
These are records at gains in $[jh,jh+1)$.

The sum of $\delta$ at all marks is bounded by
$$
    (v_0G/3)/(1-2^{-(h-1)})
$$
by (5).

At most $v_0G/(vh)$ of the $m$ blocks can violate the up cutoff.
Choosing $C_0$ sufficiently large, for all large $m$ at least
$\rho m$ blocks satisfy the two cutoffs and have $j\ge2$, with
$\rho>0$ depending only on the chosen speeds. This follows by
discarding at most $O(G/(C_0h))$ blocks by the sum bound and then
the first two. The constants can be fixed before taking $h$ large.

At the $j$-th mark round the cumulative up count down to the nearest
multiple $L_j$ of $w$. These multiples are nondecreasing, with
$0\le L_j/w\le v_0G/w=O(m)$ for $m\ge1$. The number of full lists
is at most $\exp(C_1 m)$ by counting weakly increasing lists, with
$C_1$ independent of $h$ for $h$ sufficiently large. For each fixed
list, the $[B_-,B_+]$ intervals from Section 4 for any two indices
$j<j'$ with $j'-j\ge K$ have $B_+(j)\le B_-(j')$ for an absolute
integer $K$ depending only on $v,\eta$, by $L_{j'}\ge L_j$ and
$K>3+\alpha(v+\eta)$. At least $\rho m/K$ of the good blocks are
in one class modulo $K$.

For any given set of that many separated indices and a given list,
iterate the conditional probability estimate in increasing order.
The joint probability is at most $q_h^{\rho m/K}$ with $q_h\to0$.
One may use more input bits than $b$ in the tests, since every positive
lift of a successful residue still admits the path. Union over the
lists and at most $2^m$ sets. Choose $h$ large enough once, so
$2 e^{C_1}q_h^{\rho/K}<1$. This proves (9). If $\mu=0$ there is no
positive $p_0$ to consider. The independent counting lower bound in
[canonical.md](../audit/canonical.md) in fact shows $\mu>0$ by (2).

## 6. From unbiased residues to actual integers

For clarity here is the transfer, following [the record
argument](../audit/density.md). Work on $N\le n<2N$ with
$L=\log_2 N$. Write $F(p)=(1+p)/(\ln2-p\ln3)$. At any record with
$O(L)$ previous steps the current state is
$y=n/R+O(L)$ by the offset formula. In particular if
$y\gg L^2$ and the implicit constants are fixed, then $R\le4N/y$
for large $N$. For a fixed $y$ and cumulative counts there are then
$O(NL/y)$ possible original integers. The counts have $O(L^2)$
possibilities. Thus if in each dyadic band of relevant states the
fraction marked bad is at most $\theta$, the number of original
integers admitting **any** such bad record is $O(NL^4\theta)$,
using $y\le 2N+O(L)$.

For the lower bound choose $0<p<\mu$ sufficiently near $\mu$ and
$0<\rho<1/2$ small. We need only consider paths to 1 with at most
$20\ln(2N)$ steps by $\mu\le1/2$. Use $h=\lfloor\rho L/2\rfloor$,
$\beta=1-\alpha p$. At each record with $r<(1-\rho)L$ end a stage
when $r$ first increases by at least $\beta h$. Such a stage exists
because the final $R$ is at least $n$. Its start has $y\ge N^\rho$.
Mark $y$ bad if some $\beta h\le b\le h$ has $A_b(y)\le pb$.
In the relevant dyadic bands all periods modulo $2^h$ are complete,
and (9) gives $\theta=O(e^{-cL})$. At every other start the stage
needs more than $h$ halvings. Indeed a crossing at $b\le h$ would
give $b\ge\beta h$ and $a\le(b-\beta h)/\alpha\le pb$.
Also the first $h$ halvings cost more than $ph$ ups. Each stage gains
at most $\beta h+1$ and costs at least $(1+p)h$. Summing to gain
$(1-\rho)L$ gives at least
$((1-\rho)F(p)-o(1))\ln n$ operations, proving the first part of (1).

For the upper bound choose $\mu<p<1/\alpha$ sufficiently near $\mu$,
$\beta=1-\alpha p$, and $T=\zeta\sqrt L$ for a small fixed $\zeta>0$.
At states with $s=\lfloor\log_2 y\rfloor\ge T$ take $h=\lfloor s/2\rfloor$
and mark bad if $A_h(y)>ph$. By (2) we may take
$\theta=O(e^{-cT})$. Otherwise use a minimizing path through $h$
halvings, truncating at first gain $\beta h$ or more. Each stage costs
at most $(1+p)h$, so the cumulative cost through any completed stages
is at most $F(p)\ln R$. These are record boundaries. They have
$R\le4N$ throughout. Indeed inductively this gives an offset error
$O(L)$ at the current start and hence $R\le4N/y$ when $s\ge T$.
Since the stage raises $R$ by at most $2^h\le\sqrt y$, the induction
continues. The stage process must end or encounter a bad start
since each stage increases $r$ by at least $\beta h$. The final state
on success has $\log_2 y<T+1$, so the quadratic theorem costs
$O(\zeta^2 L)$ further steps for large $N$. Taking $\zeta$ sufficiently
small proves the second estimate on this band.

In both directions discard the inputs below $\sqrt N$ and sum over
dyadic bands for the claimed bounds up to $N$. All constants here may
depend on the tolerance, which is fixed before $N$ grows.
