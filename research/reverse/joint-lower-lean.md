# Joint dependence on the signed constant

The [all-constants moment bound](all-constants-lean.md) holds with a
constant depending on $c$. A bound polynomial in the combined *bit
lengths* of the two endpoints and $c$ would be false, both for total
length and for exceptions.

## Formal statements

For the positive integer problem with $x\mapsto3x+c$ and exact
halving, the following bounds hold for every $k\ge0$.

* Put $c=5^{2k+2}$. Some $0<x<c$ admits a path to $1$ and every such
  path has length at least $\frac25\sqrt c$. This is
  `Bounds.Signed.joint_lower` in
  [SparseSignedLower](../../Bounds/SparseSignedLower.lean).
* Put $c=2\cdot5^{k+1}$. Some $0<x<c$ admits a path to $2$ and every
  such path has at least $\sqrt{c/(30(k+1))}-1$ exceptions, where an
  exception applies $3x+c$ to an even input. This is
  `Bounds.Signed.joint_exception_lower` in
  [SparseSignedExceptions](../../Bounds/SparseSignedExceptions.lean).

These are worst cases across growing constants. The proofs do not give
such exception lower bounds in the original $c=1$ problem.

## Argument

First put $d=5^{k+1}$. Use the $5^k$ sources
$x_j=16^j\bmod d$ for $0\le j<5^k$. They are positive and distinct
by the lifting-the-exponent identity
$v_5(16^n-1)=1+v_5(n)$ for $n>0$. They reach $1$ in the problem
with $c=d$ by [the unit criterion](universal.md) since
$2^{4j}\cdot1\equiv x_j\bmod d$.
Any fixed pair of counts $(a,b)$ can serve at most one of them
because $3^a x\equiv 2^b\bmod d$ and $3$ is a unit. Thus for
$AB<5^k$ some source has no path with $a<A$ and $b<B$.
The total length result uses $2k+1$ in place of $k$ and
$A=B=2\cdot5^k$.

For ups alone, $2^b\le(3+d)^a x<2^{3(k+1)(a+1)}$ because every
up operation at a positive integer multiplies by at most $3+d$.
Let $T$ be least with $5^k\le3(k+1)T^2$ and take
$A=T-1$, $B=3(k+1)(T-1)$. Every path for the resulting source has
$a\ge T-1$. Double the constant and both endpoints. This preserves
reachability and requires all states to be even on *every* path,
because odd states stay odd for an even constant. Halve the states
to get the original path, so the new exception count equals its up
count. This gives the second bound.

## Reproduction and trust

After [Lean setup](../../LEAN.md), run

```sh
lake --no-cache build Bounds.SparseSignedExceptions
lake env lean --stdin <<'EOF'
import Bounds.SparseSignedExceptions
#print Bounds.Signed.Marked
#print axioms Bounds.Signed.marked_double
#print axioms Bounds.Signed.joint_lower
#print axioms Bounds.Signed.joint_exception_lower
EOF
```

The proof uses mathlib's `Nat.emultiplicity_pow_sub_pow`.
The two existence theorems inherit `Lean.ofReduceBool` and
`Lean.trustCompiler` from the upstream criterion used to guarantee
reachability. The doubling correspondence uses only ordinary
logical axioms. Neither new module adds native checks or admissions.
