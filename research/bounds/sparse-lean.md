# Lean proof of sparse forward blocks

[Bounds/SparseVerified.lean](../../Bounds/SparseVerified.lean) proves
`Bounds.sparseProfiles`, the path input to the
[arithmetic bound](../recurrence/ladder.md#4-a-sparse-arithmetic-bound).
The statement uses the stronger of two interfaces. In
[Profile](../../Bounds/SparseProfile.lean), there is one absolute integer
$c>0$. For each $m\ge0$ put $R=c(m+1)$. There is a number of terms
$1\le J\le R$ that works for every $x>0$ and every integer $L$ with
$\lfloor\log_2 x\rfloor\le L$. With $N=R(L+1)$, at least one of the
following holds.

* A path from $x$ to $1$ costs at most $N$ operations.
* A path with $a$ up steps and $b$ halvings reaches $y$ with
  $2^m y\le x$, $a\le b$, $a+b\le N$ and $1\le 2^b/3^a\le2^R$.
  For integers $c_t$ and nonnegative exponents $i_t,j_t$,
  $$
     x+\sum_{t=1}^J c_t\frac{2^{j_t}}{3^{i_t}}
       =\frac{2^b}{3^a}y,\qquad
     |c_t|\le 2^R,\quad i_t+j_t\le N,\quad
     2^{-R}\le\frac{2^{j_t}}{3^{i_t}}\le2^R.
  $$

All paths are upstream `Runs` witnesses. Each U and each D costs one.
The expansion is over rationals with **integer** coefficients.
The derived `Bounds.linearBlocks` and `Bounds.sparseBlocks` expose the
[Block](../../Bounds/Block.lean) interface with $D=1$ as a witness.

## Argument

[Expansion](../../Bounds/SparseExpansion.lean) handles zero padding,
joining term vectors and scaling by the ratio $r$ of a preceding
path. Scaling translates the exponent pair by the prefix counts.

* [Packets](../../Bounds/SparsePackets.lean) proves that a bounded
  local offset $e$ after a prefix of ratio $r=2^b/3^a\in[1/128,2]$
  contributes one term $(3^i e)2^b/3^{a+i}$. Both a short word and
  a local shadow guarantee integrality of $3^i e$ for $i\le200$.
  The final extra halving of a lifted loop contributes $-r/2$ at
  its new cumulative ratio. There is at least one halving in its
  counts, so this too is a single term.
* [Choice](../../Bounds/SparseChoice.lean) retains the exact signed
  suffix shift $v$ in the rectangle proof. A terminal replacement
  at shadow $d$ and ratio $r$ gives $x+d=r(y+v)$. Since $ry\ge x$
  and $r\ge1$, $0\le v\le d\le8$. This adds the term $-rv$ to $d$.
* [Descent](../../Bounds/SparseDescent.lean) carries the expansion
  through the local alternatives, loops and discarded paths. The
  budget on exponents persists across replacement, even when the
  new path uses fewer operations. For $x\ge50000$, a decrease with
  $2001y\le2000x$ takes at most $11\cdot10^9\lfloor\log_2x\rfloor$
  operations and needs at most $51\cdot10^6$ terms. The per-descent
  bound on coefficients, term ratios and their reciprocals, and
  final ratio is $H=256\cdot3^{200}$.
* [Iterate](../../Bounds/SparseIterate.lean) composes $2000m$ such
  decreases, allowing an early exit from the fixed small range.
  Bernoulli's inequality gives $2\cdot2000^{2000}\le2001^{2000}$.
  The ratio bounds after composition are at most $H^{2000m}\le
  2^{816000m}$. Both the exponent budget and term count add across
  the decreases.

## Verification and trust

Use the pinned setup and certificate generation in
[LEAN.md](../../LEAN.md). Run from the repository root with Lean 4.28.0.

```sh
lake --no-cache build Bounds.SparseVerified
lake env lean --stdin <<'EOF'
import Bounds.SparseVerified
#print axioms Bounds.Sparse.profile
#print axioms Bounds.sparseProfiles
#print axioms Bounds.linearBlocks
#print axioms Bounds.sparseBlocks
EOF
```

The conditional iteration `Bounds.Sparse.profile` uses only
`propext`, `Classical.choice` and `Quot.sound`. The unconditional results
also use `Lean.ofReduceBool` and `Lean.trustCompiler` through the existing
native certificates for LocalVerified, Loops, ReplaceVerified and the
external upstream criterion. The small-range bound uses the upstream
qualitative proof. No new native checks, custom axioms or unfinished
proofs occur in these modules.
