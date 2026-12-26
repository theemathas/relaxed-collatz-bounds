# Typical lower bound from equal operation words

For any fixed
$$
 0<p<p_*=\frac{\ln(2d)}{\ln(1/u)},\qquad
 d=\frac{67287}{100000},\quad u=\frac{43}{100},
$$
there is a $c>0$ such that apart from $O(N^{1-c})$ starts $n\le N$,
$$
 \tau(n)\ge F(p)\ln n,\qquad
 F(p)=\frac{1+p}{\ln 2-p\ln 3}.
$$
In particular the coefficient **4.4** is admissible, without any
restriction on exceptions. Here $p_*$ is about $0.35184$, and the
limiting coefficient $F(p_*)$ is about $4.4090$. This strengthens
the unrestricted lower bound in [density.md](density.md). It needs
neither the upstream covering nor any upper bound on path length.

## Proof

With $a$ up steps and $b$ halvings, a word acts over the rationals
as $(3^a x+c)/2^b$. Call two words equivalent if they have the same
$(a,b,c)$. Replacing an entire contiguous subword by an equivalent
one preserves the affine map by composition. For positive integer
starts, legality is preserved as well. A nonintegral dyadic
intermediate result has a reduced denominator divisible by 2, which
persists under $U$ and only increases under $D$. Thus an integral
final endpoint forces every intermediate value to be integral,
as used in [the upstream paper, Section 2](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex).

Encode words of a fixed length in binary with $D=0,U=1$ and the
earliest letter most significant. Choose the largest code in each
equivalence class. These representatives avoid every contiguous
factor for which the verifier knows a larger equivalent replacement.
For example $DUUDUDD$ can be replaced by $UUDDDDU$. A representative
of a word ending in a halving is allowed to end in an up step. Only
the total counts and the legal residue matter for unrestricted
paths. A replacement may change the number of exceptions.

The finite check below gives a deterministic automaton for avoiding
the forbidden factors, with a function $V$ positive on nonrejecting
states and zero on rejecting states. At every nonrejecting state $s$
with successor states $s_D,s_U$ it verifies
$$
 d V(s_D)+u V(s_U)\le V(s).
$$
Stop on rejection. An induction on word length shows that the sum of
$d^b u^a V(s_{\rm end})$ over all surviving words of any one length
is bounded by $V(s_{\rm root})$. In particular the sum of their weights
$d^b u^a$ is bounded by an absolute constant.

Fix $p<p_*$. For each $b$, the number of representatives with
$a\le pb$ is $O((b+1)(d u^p)^{-b})$ since each has weight at least
$(d u^p)^b$ and only $O(b+1)$ lengths arise. Each representative
is legal on at most one residue modulo $2^b$. Hence the fraction of
residues permitting any such path is $O((b+1)(2d u^p)^{-b})$, which
decays exponentially. This replaces the unrestricted binomial bound
in [the record argument](density.md#lower-bounds-by-recording-new-maxima).
Use a slightly larger $p$ still below $p_*$ in that argument to
absorb the loss from stopping before the last small scales. This proves
the claim. For a short exact check of the rounded coefficient take
$p=45/128$, compare $(2d)^{128}u^{45}>1$, and use $\ln 2<0.693148$
and $\ln 3>1.098612$.

## Computation

The search in [rewrites.cpp](rewrites.cpp) is untrusted. It merges
sorted lists of offsets for each pair of counts by prepending $U$
or $D$. The former adds $3^{a-1}$ to the shorter offset and the
latter doubles it. At a tie the $U$ choice wins. A duplicate with
first letter $D$ is output with the winning word unless its prefix
of length one less was itself redundant. This keeps the list small.
No assumption of completeness is used in the proof.

The verifier [pressure.cpp](pressure.cpp) checks both words of each
proposed rewrite directly. Its prefix tree stores the forbidden
words. In breadth-first order it computes the longest proper suffix
which is a tree prefix (failure link). A missing transition is inherited
from that suffix, or returns to the root when the current state is
already the root. Thus after each letter the state is the longest
suffix that is a tree prefix. Reject when this suffix, or any of its
failure ancestors, is a forbidden word. This detects exactly the
prescribed factors. A partial list would still give a valid bound if
the potential check passed.

At every iteration the verifier tests the entire potential on the
automaton with integer arithmetic. The update only proposes candidates.
At lengths at most 32, offsets are bounded by
$2^b(3^a-1)/2<3^{32}$, and the state count is capped below $2^{31}$.
Potential entries are capped at $10^{14}$, so all weighted sums are at
most $110287\cdot10^{14}<2^{64}$. The checker uses unsigned 64-bit
arithmetic for these sums.

Run from the repository root in Bash with GNU C++17 and several GiB
of free memory for the search.

```sh
set -eu -o pipefail
mkdir -p scratch/review
for name in rewrites pressure; do
  g++ -O3 -std=c++17 -Wall -Wextra research/audit/$name.cpp -o scratch/review/$name
done
scratch/review/rewrites | scratch/review/pressure
python3 - <<'PY'
assert (2*67287)**128*43**45 > 100000**128*100**45
assert (128+45)*10**6*10 > 44*(128*693148-45*1098612)
PY
```

The observed state count was 473,513. The potential passed on
iteration 205.
