# Signed reachability with no coprimality hypotheses

[Bounds/SparseSignedMoment.lean](../../Bounds/SparseSignedMoment.lean)
proves `Bounds.Signed.all_constants`. Fix **any** integer $c$.
The operations on positive integers are $x\mapsto3x+c$ if this stays
positive and $x\mapsto x/2$ at even inputs. For a constant
depending only on $c$, whenever any path connects a given ordered pair
of positive integers of binary logarithms less than $L+1$, one exists
with operation counts $a,b$ satisfying
$$
  \lfloor\log_2 L\rfloor(a+b)
  \le C_c(1+\lfloor\log_2\lfloor\log_2 L\rfloor\rfloor)L^2.
$$
Use zero as the binary floor logarithm of zero. Thus the bound on
length is $O_c(L^2\log\log L/\log L)$ for large $L$.
This concerns the shortest path, with no requirement to realize any
particular count pair. It neither assumes a uniform bound in $c$ nor
proves that all pairs are reachable.

## Reduction to the signed unit case

The [signed unit construction](signed-lean.md) applies above the fixed
point $-c/2$ when $\gcd(c,6)=1$ and the target is a unit modulo three.
Use its stronger moment version
[Bounds.Signed.moment](../../Bounds/Moment.lean).
The other cases reduce by the following [splittings](../../Bounds/SparseSignedSplit.lean)
and [size estimates](../../Bounds/SparseSignedSmall.lean).

* If $c=0$, then $2^b y=3^a x$ for every path $x\to y$.
  In particular $3^a\mid y$ and $2^b\mid x$, giving $a,b\le L$.
* If $c=2d\ne0$, an odd state forces an all-up tail. The even
  initial segment, up to but excluding any halving landing at an
  odd integer, may be divided by two to give a path for constant $d$.
  Rescale the shorter path by two and append the omitted halving
  and odd tail if present. For the tail starting at $z$,
  $2y+c=3^a(2z+c)$. Remove the tail if stationary. Otherwise
  $a\le L+|c|+1$, and $z$ fits the same enlarged log budget.
* If $c=3d\ne0$, any first up step enters the multiples of three
  permanently. The initial all-down segment costs at most $L$ and
  ends at $z\le x$. Keep that first up step, then divide the
  remaining path by three, giving the problem for constant $d$
  starting at $z+d$ with log budget $L+|d|+1$. Rescale by three
  after shortening. A path without ups already costs at most $L$.
* Once $\gcd(c,6)=1$, a path starting at or below $-c/2$ costs
  at most $|c|$ after removing stationary moves. If $3\mid y$,
  a path can only consist of halvings. Otherwise use the unit
  theorem since a path guarantees the necessary orbit condition.

[Bounds.Signed.Shape.transfer](../../Bounds/SparseSignedAll.lean)
formalizes the reduction by strong induction on $|c|$. The
[rate interface](../../Bounds/SparseSignedRate.lean) only requires
$\lfloor\log_2 L\rfloor (L+1)^e\ll F(L)$ and
$F(L+1)\ll F(L)$ for $L\ge1$ to transfer a bound of the form
$\lfloor\log_2 L\rfloor(a+b)^e\ll_c F(L)$ from the unit case.
The implied constant from this proof can grow rapidly with $|c|$.

## Reproduction and trust

After the setup in [LEAN.md](../../LEAN.md), run

```sh
lake --no-cache build Bounds.SparseSignedMoment
lake env lean --stdin <<'EOF'
import Bounds.SparseSignedMoment
#print Bounds.Signed.Path
#print Bounds.Signed.Counted
#check Bounds.Signed.all_constants
#print axioms Bounds.Signed.Shape.transfer
#print axioms Bounds.Signed.all_constants
EOF
```

The transfer itself uses only the standard logical axioms. The
unconditional theorem inherits `Lean.ofReduceBool` and
`Lean.trustCompiler` through the verified moment bound's existing
finite checks. The reduction contains no native evaluation or
unfinished proofs.
