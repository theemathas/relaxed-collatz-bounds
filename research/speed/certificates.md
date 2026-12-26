# Finite certificates for the exact dyadic speed

The [speed theorem](lean.md) uses $\mu$, the asymptotic minimum
number of ups per halving on a uniformly random binary input.
This note gives a two-sided rational approximation theorem for $\mu$.
The proof and the verification algorithm are in Lean 4.28.0.
The stopping test for a particular tuple is elementary. Exhaustive
search is prohibitive except for very coarse accuracy.

## The algorithm

Let $A_j(x)$ be the minimum number of ups in any path from $x$
making $j$ halvings, with unrestricted endpoint. The search is finite
since $A_j(x)\le j$ by taking an up only at an odd state.
The [bounded recursion](../../Bounds/LadderSpeedCompute.lean)
tests $A_j(x)+j\le k$ by trying legal first operations and
decrementing $k$. Counting the failed up budgets $0,\ldots,j-1$
recovers $A_j(x)$ exactly.

Every $n\ge0$ gives the upper bound
$$
 U_n=\frac{1}{(n+1)2^{n+1}}\sum_{x<2^{n+1}} A_{n+1}(x).
$$
Their infimum is $\mu$. For a lower bound take rational $c$ and
integers $B,C,H$ with $2\le c\le C$, $3\le B$ and $H\ge1$.
Put
$$
 W=2BC+1,\quad d=W+C,\quad k=2(B+3)d.
$$
Count the number $M$ of $0\le x<2^{WH}$ such that some
$j\in[H,WH]$ satisfies $c A_j(x)\le j$. The [test](../../Bounds/LadderSpeedSound.lean)
and the bound it certifies are
$$
           2H\,2^k M\le 2^{WH}
     \quad\Longrightarrow\quad
           \mu\ge L(c,B)=\frac{B-2}{Bc}.
$$

[Completeness](../../Bounds/LadderSpeedCertificate.lean) means that
whenever $0\le p<\mu$, some successful test gives $L(c,B)>p$.
Consequently, given any positive rational tolerance $\epsilon$,
enumerate tuples $(c,B,C,H,n)$ until the difference between $U_n$
and the certified lower bound is less than $\epsilon$.
Use zero as a valid lower bound for failed or invalid tests.
[The verifier](../../Bounds/LadderSpeedEnclose.lean) returns a Boolean
for each tuple. The existence of an accepting tuple and validity
of every accepted enclosure are both formally proved.
No bound on the runtime of exhaustive search is claimed.

## Soundness

Suppose the test succeeds and write $L=L(c,B)$.
For each $m$ put $b=BmH$. A witness to $A_b(x)\le Lb$ has
$b-\lceil c A_b(x)\rceil\ge mH$. Use the
[tilted first passages](../../Bounds/SpeedRecordChain.lean)
of $b'-\lceil c a'\rceil$ through the levels $iH$, $0\le i\le m$,
where $a',b'$ count the ups and halvings so far.
If $a_i$ is the up count at this crossing, its halving count is
$b_i=iH+\lceil c a_i\rceil$. Its state has the form
$$
            \left\lfloor\frac{3^{a_i}x}{2^{b_i}}\right\rfloor+l,
            \qquad l\in\{0,1\}
$$
by [tightness](../../Bounds/SpeedRecordTight.lean).
Since $a_m\le b$, at least half the indices $i<m$ have
$a_{i+1}-a_i\le2BH$. For each such
[segment](../../Bounds/LadderSpeedSegments.lean),
$j=b_{i+1}-b_i$ satisfies $H\le j\le WH$ and
$c(a_{i+1}-a_i)\le j$ by the ceiling formula. Thus its starting
state belongs to the event counted by $M$.

Encode the nondecreasing labels $u_i=\lfloor a_i/H\rfloor\le Bm$.
Given a label at index $i$, let
$\ell=iH+\lceil c u_i H\rceil$. There are $H$ possibilities for
$a_i$ and two for $l$. In each case
$\ell\le b_i\le\ell+CH$. Conditional on any first $\ell$ bits
of $x$, the remaining bits at $b_i$ enter the affine read with an
odd multiplier. Thus the conditional probability of any of these
$2H$ successes is at most $2H M/2^{WH}\le2^{-k}$, using a
[window of $dH$ bits](../../Bounds/LadderSpeedBlock.lean)
after $\ell$.

From at least $m/2$ successes one congruence class modulo $d$
gives at least $m/(2d)$ of them with ordered disjoint windows.
Conditional probabilities then multiply for each prescribed list
and subset. There are at most $2^{(B+1)m}$ lists by encoding
$\{u_i+i:i<m\}$ and at most $2^m$ subsets.
The [explicit union bound](../../Bounds/LadderSpeedCost.lean)
is $2^{(B+2)m-km/(2d)}=2^{-m}$.
Taking sufficiently many input bits covers all the tested windows,
while the original event depends only on $b$ bits.
If $L>\mu$, [upper-tail concentration](../../Bounds/DensityExponential.lean)
gives the opposite limit, a contradiction.

## Completeness and trust

For $0\le p<\mu$ choose $c$ rational with $p<1/c<\mu$.
It satisfies $c\ge2$ since $\mu\le1/2$.
Take $B$ sufficiently large for $L(c,B)>p$, and take $C\ge c$.
The [lower-tail theorem](../../Bounds/SpeedTilt.lean)
gives $M/2^{WH}\le (WH+1)e^{-tH}$ for some $t>0$ and all
sufficiently large $H$. This eventually beats $2^{-k}/(2H)$.

After the [Lean setup](../../LEAN.md), run
`lake build Bounds.LadderSpeedEnclose`.
In a Lean file the following are reproducible checks.

```lean
import Bounds.LadderSpeedEnclose
open Bounds.Speed.Certificate
#print axioms minimum_eq
#print axioms upper_iff
#print axioms sound
#print axioms lower_iff
#print axioms verify_sound
#print axioms verify_complete
#eval upper 4          -- 39 / 80
#eval census 2 4 8     -- 209
#eval verify 1 0 0 0 0 4  -- true, using the zero fallback
```

The soundness results, exact recursion and upper characterization
use only `propext`, `Classical.choice`, `Quot.sound`.
The lower characterization and enclosure completeness additionally
use `Lean.ofReduceBool`, `Lean.trustCompiler` via the lower-tail
theorem's restart certificate. The small evaluations above are
examples only. No numerical lower certificate from this search
is claimed.
