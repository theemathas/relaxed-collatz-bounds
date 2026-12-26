# Lean proof of the signed quantitative orbit criterion

[Bounds/SparseSignedSaving.lean](../../Bounds/SparseSignedSaving.lean)
proves `Bounds.Signed.saving`. For each $c\in\mathbb Z$ coprime to
$6$ there is $C_c\in\mathbb N$ such that, whenever $x>0$, $2x+c>0$,
$3\nmid y$, and the binary floor logarithms of $x,y$ are at most $L$,
the following are equivalent.

* $c\mid2^b y-3^a x$ for some nonnegative $a,b$.
* A positive path from $x$ to $y$ with $a$ operations $u\mapsto3u+c$
  and $b$ exact halvings exists for some $a,b$ satisfying
  $$
    \lfloor\log_2 L\rfloor(a+b)^2\le C_c L^4.
  $$

The two count pairs need not agree. This gives the qualitative criterion
of [the signed extension](universal.md) and the rate
$O_c(L^2/\sqrt{\log L})$ for large $L$. The proof below differs from
the rational scaling proof by using integral surrogates. It needs no
new finite certificates for signed moves.

## Counted surrogates

[Run](../../Bounds/SparseSignedRun.lean) defines
`Bounds.Signed.Counted` directly by three constructors. There is an
empty path at a positive integer, a single up step before an already
positive path, and a single exact halving of twice the next state.
For an ordinary path $X\to Y$ with counts $a,b$, a simultaneous
translation
$$
  x=cX+2^b q,\qquad y=cY+3^a q,\qquad q\in\mathbb Z
$$
gives a signed path $x\to y$ with those counts if both endpoints are
positive. Positivity propagates from the source for positive $c$ and
from the target for negative $c$.

[Precision](../../Bounds/SparseSignedPrecision.lean) allows a prescribed
positive endpoint $x$ to be replaced by an arbitrarily large natural
number $X$ with $x=cX+p^T q$ for $p=2$ at a source or $p=3$ at a
target. It is essential to bound the necessary $T$ in terms of $x$,
since $X$ itself may have arbitrarily large logarithm.

The central lemma is `Bounds.Signed.Lift.valuation`. Assume $x>0$,
$x\ge10|c|$, $0<u\le2^n$, $|d|\le5$, and $u(X+d)=p^k w$ for a natural number
$w$. Put $N=n+\lfloor\log_2 x\rfloor+2$. If $T\ge N$, then $k<N$.
Indeed $0<u(x+cd)<p^N$ whereas
$$
    u(x+cd)=c p^k w + u p^T q.
$$
If $k\ge N$ the right side would be an integral multiple of $p^N$.

* In [Forward](../../Bounds/SparseSignedForward.lean), a ready path of
  counts $a,b$ ending at $Y$ satisfies $3^a(X+d)=2^b(Y+1)$. Use
  $n=2a$ or any larger bound to control the exact valuation of $Y+1$
  and hence the cost of the next loop. The bounded replacement count
  gives $T=O(\log x)$.
* In [Reverse](../../Bounds/SparseSignedReverse.lean), a shadow with
  denominator $2^s$ has $2^s(X-d)=3^k w$. Use $n=s$ and the displacement
  $-d$ to control the exact trit valuation. Again $T=O(\log x)$
  suffices over all replacements. One spare trit preserves the unit
  condition at the translated smaller endpoint.

## Returning to positive states

[Scale](../../Bounds/SparseSignedScale.lean) bounds the ordinary
displacement $rY-X$ by the sum of the absolute term bounds. Translation
multiplies this displacement by $c$. Its magnitude stays bounded for
fixed $c$. The lower and upper bounds on $r$ are absolute.
[Program](../../Bounds/SparseSignedProgram.lean) combines these facts.
Above a fixed threshold a signed decrease in either direction changes
the larger endpoint $u$ to a positive $v$ satisfying
$4001v\le4000u$ and $u\le2^P v$ with a fixed $P$. The forward case
retains $2v+c>0$. The reverse case retains $3\nmid v$.

[Blocks](../../Bounds/SparseSignedBlocks.lean) groups $4000m$ decreases
whenever $\lfloor\log_2u\rfloor\ge4000Pm$. The [reflected expansion](reflection-lean.md)
also applies here. With $J=4000Pm$ there are $J$ terms, each with
coefficient magnitude, ratio and reciprocal at most $2^J$ and exponent
sum at most $J(\lfloor\log_2u\rfloor+1)$. The same last bound applies
to the number of operations.

[Cost](../../Bounds/SparseSignedCost.lean) defines the minimum cost of
entering a fixed bounded set in either direction. Blocks with $m=1$
give the preliminary quadratic bound. [Sample](../../Bounds/SparseSignedSample.lean)
uses the logarithm of the actual path source for the arithmetic
estimate. Its bit length differs by at most $J$ from that of $u$.
After the cost estimate on both sides, concatenate using a bounded
bridge. The two remaining bounded endpoints still obey the orbit
test by symmetry and transitivity. The existing qualitative
`Bounds.Signed.reach_iff` suffices on this finite set.

## Reproduction and trust

Use the pinned setup and certificate generation in
[LEAN.md](../../LEAN.md), then run from the repository root.

```sh
lake --no-cache build Bounds.SparseSignedSaving
lake env lean --stdin <<'EOF'
import Bounds.SparseSignedSaving
#print Bounds.Signed.Counted
#print Bounds.Signed.Orbit
#check Bounds.Signed.saving
#print axioms Bounds.Signed.Counted.translate
#print axioms Bounds.Signed.Lift.valuation
#print axioms Bounds.Signed.Blocks.transfer
#print axioms Bounds.Signed.saving
EOF
```

The counted translation, valuation bound and conditional sample
transfer use only standard logical dependencies. The unconditional
result additionally uses `Lean.ofReduceBool` and `Lean.trustCompiler`
through existing native checks in the ordinary construction and pinned
upstream criterion. These signed modules add no native check, custom
axiom or unfinished proof.
