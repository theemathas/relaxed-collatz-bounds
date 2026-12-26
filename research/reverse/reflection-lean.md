# Lean proof of the reverse saving via reflected exponents

[Bounds/SparseReverseSaving.lean](../../Bounds/SparseReverseSaving.lean)
proves the following uniform theorem, `Bounds.all_pairs_saving`.
There exists $C\in\mathbb N$ such that for every $L,x,y\in\mathbb N$ with
$x>0$, $3\nmid y$ and both floor binary logarithms at most $L$, there
are counts $a,b$ and an upstream `Runs x a b y` witness satisfying
$$
        \lfloor\log_2 L\rfloor(a+b)^2 \le C L^4.
$$
Lean's natural logarithm with base two uses the convention
$\lfloor\log_2 0\rfloor=0$. The displayed inequality alone is vacuous
for $L\le1$. The proof also gives `Bounds.reverseTau_saving` for the
minimum from $1$ to $y$, with $L=\lfloor\log_2 y\rfloor$.

The argument uses [the inverse construction](proof.md), with an
additional observation that lets us reuse **exactly** the forward
sparse arithmetic lemma. This gives a weaker rate than the informal
common-divisor refinement but does not require a second arithmetic
theorem with the primes exchanged.

## Reflection

Let $r(a,b)=2^b/3^a$. During one reverse descent the actual path goes
from $x$ to $y$ with counts $(a,b)$ and ratio $R=r(a,b)$. Record the
reverse displacement in the form
$$
 d=y-\frac{x}{R}=\sum_t\frac{c_t}{r(i_t,j_t)},
 \qquad 0\le i_t\le a,\quad 0\le j_t\le b.
$$
Here $c_t$ are signed integers, and $|c_t|$, $r(i_t,j_t)$ and
$1/r(i_t,j_t)$ are bounded by $H=256\cdot3^{200}$.

* A local prefix $z\to x$ of counts $(p,q)$ contributes the integer
  $2^q x-3^p z$ divided by $r(a,b+q)$. A dyadic shadow $e$ at $x$
  contributes $2^s e$ divided by $r(a,b+s)$, where $2^s e$ is
  integral. At a shadow, the displacement for the new replacement
  becomes $y-(x-e)/R$. The trace then uses bounds $(a,b+s)$.
* The key is **not losing either bound when a path is discarded**.
  Write $(A,S)$ for the trace bounds at replacement. We have
  $r(A,S)\ge1/2$, initially with $A=0$, and subsequently because
  $R>999/1000$ while searching for a shadow. Normalization gives
  $b'\ge S+16$, $r(k,b')\le2$. Thus $3^k\ge 2^{S+15}\ge3^{A+5}$.
  The tile debits at most five up steps and nine halvings, so the
  new counts dominate $(A,S)$ coordinate by coordinate. The exact tile
  identity for the new ratio $R'$ is $x'=t+R'(y-d)$. The correction
  is $-t/R'$, using both new counts as its exponent pair. Its numerator
  $t$ is bounded by the tile's short-word test. For a switch $t=0$.
* At success multiply by $R$, turning each reciprocal into
  $r(a-i_t,b-j_t)$ with **nonnegative** exponents. The identity is now
  $x+\sum_t c_t r(a-i_t,b-j_t)=R y$. This is a forward expansion on
  the smaller endpoint $x$. No transformed path or change to the
  legal operations is needed.

[Trace](../../Bounds/SparseReverseTrace.lean),
[Choice](../../Bounds/SparseReverseChoice.lean) and
[Descent](../../Bounds/SparseReverseDescent.lean) implement these steps.
They also prove $8\le HR$ and $Ry-x\le5$ at termination, so $y\le Hx$.
One descent needs at most 140,000 terms.
[Iteration](../../Bounds/SparseReverseIterate.lean) composes them in
forward order, allowing $H^2$ as the bound per descent.

## Using the forward lemmas

[The reverse profile](../../Bounds/SparseReverseProfile.lean) proves
`Bounds.reverseProfiles`. For an absolute integer $c>0$, each block
parameter $m\ge0$ admits $1\le J\le P=c(m+1)$ with the following
property. Given a unit $y$ and $L\ge\lfloor\log_2 y\rfloor$, either
$1\to y$ costs at most $P(L+1)$, or a path $x\to y$ with unit $x$
satisfies
$$
  2^m x\le y\le 2^P x,\qquad
  a\le b+P,\qquad a+b\le P(L+1).
$$
The expansion above has $J$ terms, each with exponent sum at most
$P(L+1)$ and bounds $2^P$ on the coefficient magnitude, ratio and
reciprocal ratio. Both [forward](../bounds/sparse-lean.md) and reverse
blocks therefore use the same [SparseEq](../../Bounds/Block.lean).

* [An independent subquadratic estimate](../../Bounds/SparseReverseSubquadratic.lean)
  uses the [exceptional scale bound](../../Bounds/Exceptional.lean).
  Each expensive reverse block charges the bit length of the smaller
  endpoint. All such lengths are distinct. `Bounds.all_pairs_subquadratic`
  obtains $d(a+b)\le L^2$ for every fixed $d$ and all sufficiently
  large $L$, uniformly in both endpoints.
* [The stronger quantitative proof](../../Bounds/SparseReverseSaving.lean)
  applies [the ladder estimate](../../Bounds/Rate.lean) at
  $X=\lfloor\log_2 x\rfloor$. We have
  $\lfloor\log_2 y\rfloor\le X+P$, so the expansion fits the bound
  $2^{2P}(X+1)$ on exponents. Starting above $3sP$ bits leaves room
  for $2P\le X/s$. This allows the same
  [telescoping and optimization](../../Bounds/Saving.lean) as in
  the forward proof. The auxiliary lemma `Bounds.saving_mono`
  raises the individual logarithm bound to any common $L$, using
  the quadratic bound in case the individual bit length is below
  $\sqrt L$.

## Reproduction and trust

Use the pinned setup and certificate generation in
[LEAN.md](../../LEAN.md), then run the following from the repository root.

```sh
lake --no-cache build Bounds.SparseReverseSubquadratic Bounds.SparseReverseSaving
lake env lean --stdin <<'EOF'
import Bounds.SparseReverseSubquadratic
import Bounds.SparseReverseSaving
#print axioms Bounds.Sparse.Reverse.Trace.reflect
#print axioms Bounds.Sparse.Reverse.profile
#print axioms Bounds.reverseProfiles
#print axioms Bounds.all_pairs_subquadratic
#print axioms Bounds.reverseTau_saving
#print axioms Bounds.all_pairs_saving
EOF
```

The reflection and conditional profile lemmas use the standard three
logical dependencies. The final theorems also use `Lean.ofReduceBool` and `Lean.trustCompiler`
through the already verified native Boolean checks in the forward and
inverse path constructions and the pinned upstream proposition.
No new native checks, custom axioms or incomplete proofs occur in these
modules.
