# Lean project

## Build and reproduce

Use Lean 4.28.0 with the external
[RelaxedCollatz project](https://github.com/Leeham06972452/relaxed-collatz-conjecture/tree/c647b37ea852839c70535d32f80eba1755bf1cbe/lean)
at revision `c647b37ea852839c70535d32f80eba1755bf1cbe`.
Build it in a separate checkout following its README, retaining its pinned
Lake dependencies. This cloud environment already supplies those artifacts.
Set `RELAXED_COLLATZ_UPSTREAM` to the checkout root. From this repository root
run the following with Bash, g++ supporting C++17 and Python 3.12.

```sh
sh setup-lean.sh
bash lean-certificates.sh
lake --no-cache build
lake env lean Audit.lean
bash audit-all.sh
```

`setup-lean.sh` checks the upstream revision and links its directory and
installed dependencies. No upstream source or data are vendored. Avoid
`lake clean` or updating shared dependencies through these links.

`lean-certificates.sh` generates four untracked text files in `.lake/inputs`.
Search takes several minutes here. The inverse tree comes from
[pack-reverse.py](pack-reverse.py). The forward part reuses the generators
under [research/audit](research/audit/) and packs repeated witness rows
with [pack-lean.py](pack-lean.py). The [canonical potential](research/speed/canonical-lean.md)
uses `research/speed/canonical.sh` to produce `canonical.txt`. Run this step once per checkout and again
if changing the generators. After changing any generated file, force
recompilation of the affected `*Verified.lean` module, for example by
moving the project's own `.lake/build` aside before the next build.
Lake may otherwise reuse a cached module despite changes to `include_str`
inputs. Neither generating nor parsing a witness is a trusted proof step.

## Main results

For the current theorem list and links to the proof modules see
[the second research session](research/SESSION2.md). The strongest
uniform bound is now [steps_log_saving](Bounds/LogBound.lean), which
counts individual operations and includes the case of a target other
than 1. The remaining sections describe the initial proof and the
dependencies still in use.

## Statements and proof map

[Bounds.lean](Bounds.lean) proves `Bounds.descent`. For every integer
$x\ge50000$ some path reaches $y$ with $2001y\le2000x$ and costs at most
$11000000000\lfloor\log_2 x\rfloor$ steps. This constant is deliberately
loose. `Bounds.quadratic` and `Bounds.tau_quadratic` give an absolute
$C\in\mathbb N$ such that
$\tau(x)\le C\lfloor\log_2 x\rfloor^2$ for all $x\ge2$.
They have no unproved hypotheses. The proof uses qualitative reachability
on a finite set, so the final constant is existential.

* [Length](Bounds/Length.lean) relates a path with exactly $n$ edges of the
  upstream `Step` relation to `Runs x a b y` with $a+b=n$. It defines the
  minimum `tau` on positive inputs and proves attainment and minimality.
* [Iteration](Bounds/Iteration.lean) shows 4,002 fixed-factor decreases
  suffice to halve an input above twice the cutoff. It deduces the quadratic
  bound by strong induction, using `relaxed_collatz` for the bounded inputs.
* [Rules](Bounds/Rules.lean) and [Descent](Bounds/Descent.lean) implement
  the path replacement argument. The running ratio $r$ has lower bound
  $1/128$. Between a lifted loop and the next shadow the current value $Y$
  satisfies $x+d-r/2\le rY\le x+d+3r-7/256$. Each local word increases
  $r$ by at least $1/128000$ while each retry increases $d$ by at least
  $1/256$. Thus 130,000 local iterations and 385 passes suffice as fuel.
  At replacement, the new proof of reachability starts again at $x$.
* [Front](Bounds/Front.lean) proves a reusable prefix test for
  `prescribed_counts`, the upstream Proposition 1.2. It explicitly transfers
  the residue to the prefix output at seven-bit precision and checks that
  the remaining counts suffice. [Tree](Bounds/Tree.lean) checks full binary
  residue coverage by depth-first recursion.
* [Local](Bounds/Local.lean) checks the local alternative and initial lift
  together. All local words are decoded into offsets, with a soundness
  proof for an arbitrary code. The generated tree has 483,091 local words
  and 3,259 shadows.
* [Loops](Bounds/Loops.lean) checks 16 small cases and 15 closed phase
  intervals for the remaining loop lengths. The loop is applied to the
  actual positive integer, and the extra halving is proved legal and
  included in the count.
* [Replace](Bounds/Replace.lean) proves the algebraic lifting of the signed
  suffix and the replacement rule from the pointwise finite criterion.
  [Strips](Bounds/Strips.lean), [Chain](Bounds/Chain.lean) and
  [Rectangles](Bounds/Rectangles.lean) validate the affine chains, their
  phase intervals and the residue tree. The input has 148 residue leaves,
  97,166 dictionary entries and 1,579,680 references. The checker works
  over the rationals and uses closed intervals, including both endpoints.

## Trust and audit

There are nine uses of `native_decide` here, in
[LocalVerified](Bounds/LocalVerified.lean), [Loops](Bounds/Loops.lean),
[ReplaceVerified](Bounds/ReplaceVerified.lean),
[Backward](Bounds/Backward.lean),
[InvVerified](Bounds/InvVerified.lean),
[InvCover](Bounds/InvCover.lean),
[DensityDrift](Bounds/DensityDrift.lean),
[SpeedCanonicalVerified](Bounds/SpeedCanonicalVerified.lean) and
[RejoinSearch](Bounds/RejoinSearch.lean). The last of these repeats
the closed decision on `Backward.test 12` to use the one-target
conclusion. The external library
also uses it in `RelaxedCollatz.Verified`. This requires trust in Lean's
native compiler and runtime for closed Boolean decisions. The local and replacement
certificate soundness proofs use the upstream criterion. The canonical
potential soundness argument can be checked without that dependency.
No `sorry`, custom axioms or admitted proofs are used.

[Audit.lean](Audit.lean) prints definitions, theorem types and axiom
dependencies. The grouped traversal in `run_cmd` uses Lean's own
`CollectAxioms.collect` with a shared visited set within each trust
level. This checks the union over the explicitly listed roots, and
rejects unexpected dependencies. Each individual `#print axioms` still
starts afresh. The two groups allow only the first three or all five of
`propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and
`Lean.trustCompiler`. The descent proof abstracted over three path rules,
`descent_of_rules`, uses only the first three.

## Complete import and dependency check

Run `bash audit-all.sh` after the build. [AuditAll.lean](AuditAll.lean)
traverses the constants recorded by each loaded module under `Bounds`,
including private helpers, using Lean's own axiom traversal. The script
compares the module list with `Bounds.lean` and the complete set of Lean
sources under `Bounds/`. Any missing source module or any axiom outside
the allowed five fails the check. The more selective `Audit.lean` also
enforces the smaller trust base for designated theorems and prints
individual dependencies.

The full scan at the end of this session enumerated 11,251 declaration
entries, including 9,337 theorem entries, across 658 modules. These are
counts of entries in the module data. Generated declarations and repeated
entries such as equation lemmas are included. They do not measure how many
distinct mathematical results were obtained.

## Lower bound and structural equivalences

[Lower](Bounds/Lower.lean) proves `Bounds.Auxiliary.forced_lt` for every
odd $X>1$ and all counts $a,b$ with `Runs X a b 1`. The sum in Section 8 is
strictly below $b$. At checkpoints of the recurrence the proof maintains
$3^u(X-1)<x\le3^u X$ for the actual value $x$ and a natural $u$. The
illustrative computation in the audit yields 51 for $X=2^{20}-1$.

[Growth](Bounds/Growth.lean) defines $G(x,q)$ and $m(q)$ as in
[safety.md](research/recurrence/safety.md), proving attainment of both
extrema. [Safety](Bounds/Safety.lean) proves the exact test identity
`Bounds.safe_iff`. Its predicate `Safe` truncates nonpositive numerators
to zero, which always gives false. These results and `forced_lt` have no
native evaluation dependencies.

[Exponential](Bounds/Exponential.lean) proves `Bounds.uniform_iff_growth`,
equating the uniform logarithmic bound to the existence of integers
$k>0,q_0\ge0$ with $m(q)\ge3^q 2^{\lfloor q/k\rfloor}$ for all $q\ge q_0$.
The reverse implication uses a short argument independent of the offset
theorem. At $G(x,q)\ge2\cdot3^qx$, take a prefix of largest ratio $M$.
Every U contributes at most $M/3$ to the normalized offset, so $x\le qM/3$
and the prefix ends below or at $2q/3$. This prefix costs at most
$3q+\lfloor\log_2 x\rfloor$ since $G(x,q)\le4^qx$. Choose $q$ of order
$\log x$ using the growth hypothesis, then induct on $x$ as the new bit
length is at most half the original one above a fixed threshold. The
equivalence uses upstream reachability for small inputs. No new finite
checks are needed and neither side is asserted on its own.

## Uniform offset theorem

[Offset](Bounds/Offset.lean) proves `Bounds.offset_bound` from
[offset.md](research/recurrence/offset.md), including the case of an
arbitrary rational ceiling $M$ on all ratios attainable with at most $H$
halvings. Here is the version of the argument used in Lean.

* [Weighted](Bounds/Weighted.lean) and [Double](Bounds/Double.lean)
  prove a strengthened descent. Charge the halving count $b$ by any
  nondecreasing $W(b)$ with single-step increments at most one. If the
  comparison intervals in `Cost.Global` cost at most $C\ge1$ each, then a
  word of ratio greater than two costs at most $AC$ for an absolute $A$.
  Thus one can use interval estimates without recording an explicit cover.
* [Potential](Bounds/Potential.lean) uses $V=R(y+1/2)$. A U leaves it
  unchanged. A D adds $R/2$ with the pre-step ratio. Let $L$ be a large
  absolute constant. At level $b<H$, charge the largest $R/M$ among
  prefixes with $n+6LM\le V\le n+8LM$, or zero if none exist.
* Induct on $H$. At the first halving budget $c$ attaining ratio at
  least $M/2$, all potentials are at most $n+(4L+1)M$ by induction and
  the bound on one D. Start a comparison route there. It cannot more
  than double its ratio in the remaining budget.
* [Gap](Bounds/Gap.lean) proves that inside a comparison interval, after
  the first four levels and with $N$ halvings of precision and budget left,
  $N^2R/M\le 8LP$ for an absolute $P$. Indeed the integer difference $z$
  has $M<Rz\le8LM$ and a solution with at most $Pz$ as the **square**
  of its halving count, by the quadratic theorem and
  $\lfloor\log_2 z\rfloor^4\le65536z$. A solution in at most $N$ halvings
  would lift and violate the ratio ceiling.
* [Window](Bounds/Window.lean) sums this estimate by telescoping
  $1/N^2\le1/(N-1)-1/N$ for $N>D$. Thus $C=4+D+8LP/D$ works. Choosing
  $D=16AP+1$, $L=2A(4+D)+30001$ gives $AC\le L$. Ratio doubling must
  overshoot the remaining budget, so its cost controls the whole charge
  from $c$ through $H$. This prevents $V$ from exceeding $n+8LM$.

[Additive](Bounds/Additive.lean) then proves `Bounds.tau_from_Q`.
For $B(n,q)=\lceil\log_2(2\cdot3^qn)\rceil$ and $Q$ the first $q$ at
which the safety test fails, for every positive $n$,
$$
Q+B(n,Q)\le\tau(n)+14,\qquad \tau(n)\le Q+B(n,Q)+C'
$$
with one absolute $C'$. The first inequality pads any solution with
five UDD loops. For the second, at a failure the offset theorem forces
the maximum ratio at budget $B(n,q)$ to be at least a fixed positive
multiple of $n$. A maximizing path therefore ends at bounded height
and uses at most $q+O(1)$ up steps. These results use only the native
checks disclosed above.

## The restart lemma

[Backward](Bounds/Backward.lean) separately proves `Bounds.restart`,
the finite input to [the limiting speed argument](research/speed/proof.md).
For $y>0$ coprime to 3, $a\ge14$, $b\ge12$ and $R=2^b/3^a$ in $[72,144]$,
at least one of the following holds for some $k\in\{0,\ldots,14\}$.

* From $\lfloor Ry\rfloor-k$ one reaches $y$ with counts $(a,b)$.
* From $\lfloor R(3y+1)/3\rfloor-k$ one reaches $3y+1$ with counts $(a+1,b)$.

Here Lean computes the 12 rounds directly. Its independent checker
uses a grid denominator $200\cdot 3^{12}$, rounds pullbacks inward,
and discards intervals starting above 16. At a halving it intersects
both possible successor rows modulo 1024. The invariant $133C\le100R$
for offset $C$ is preserved after taking either first step. At the
base it implies $R\ge133/200$ since $C\ge1/2$. The cover test permits
missing residues $0,227,512$ only. The two integer parts differ by
24 to 48, so at least one has a covered residue. The resulting restart
lemma is used in the [proof of the limiting speed](research/speed/lean.md).
See also [the shrinking window](research/speed/tau-rate.md).

## Targets coprime to three

The quadratic part of [the reverse proof](research/reverse/proof.md)
is formalized as `Bounds.Inverse.quadratic` in
[InvQuad](Bounds/InvQuad.lean). The combined theorem
`Bounds.all_pairs_quadratic` gives an absolute $C\in\mathbb N$ such that
for all positive $x$ and all $y$ with $y\bmod3\ne0$,
a path from $x$ to $y$ has cost at most
$$
          C\big(\lfloor\log_2 x\rfloor^2+\lfloor\log_2 y\rfloor^2\big).
$$
The audit checks an equivalent statement in terms of individual edges.

* [InvLocal](Bounds/InvLocal.lean) checks a ternary tree of 18,360 leaves,
  with either the exact endpoint congruence of a bounded word, or a dyadic
  displacement with excess ternary precision. This reuses the forward word
  decoder. The tree checks local contractions by at least a factor
  $1000/999$ and enforces the transported offset inequality.
* [InvCover](Bounds/InvCover.lean) bisects the phase interval $[1,2]$
  and checks coverage along the other axis by exact closed intervals.
  Every selected tile specifies a window in Proposition 1.2 and a terminal
  word. The two modes handle direct success or moving to a new displacement.
  [InvPrecision](Bounds/InvPrecision.lean) extracts the exact valuation
  and normalizes the counts. [InvReplace](Bounds/InvReplace.lean)
  proves the lift and unit condition for every selected tile.
* [Inv](Bounds/Inv.lean) starts a reverse descent at any unit $y\ge2^{201}$.
  With $X$ the current state at total ratio $R$, the invariant
  $Ry-X\le12/5-R/10$ is preserved by local contractions. This bounds
  the next displacement by $4.81$ and every retry increases it by
  at least $1/8$. The proof uses at most 17 retries and 8,000 local
  contractions per pass. The resulting descent has logarithmic total
  cost. [InvQuad](Bounds/InvQuad.lean) iterates it and uses the upstream
  qualitative theorem for the finitely many small targets.

These proofs give quadratic bounds, with no use of the external interpolation
or probabilistic arguments. The only additional native Boolean decisions
for this extension are those in InvVerified and InvCover listed above.

## Signed constants

[Signed](Bounds/Signed.lean) proves the qualitative part of
[the signed extension](research/reverse/universal.md). For any signed
integer $c$ coprime to 6, positive integers $x,y$ with $2x+c>0$
and $3\nmid y$, a path through positive integers from $x$ to $y$
using exact halving and $t\mapsto3t+c$ exists if and only if
$c\mid 2^b y-3^a x$ for some $a,b\ge0$. This is
`Bounds.Signed.reach_iff`. The divisibility condition applies even
to nonunits modulo $|c|$.

* [Congruence](Bounds/Congruence.lean) proves density of the ratios
  in any specified pair of exponent classes on the range above 1,
  using a first crossing and the upstream unrestricted density result.
* [SignedLift](Bounds/SignedLift.lean) lifts the prescribed-counts
  criterion by solving the source congruence one bit at a time.
  The terminal translation then follows by coprimality. Positivity
  of intermediate states follows from the target for $c<0$, and from
  the source for $c>0$.

This qualitative proof adds no native computation. It uses the upstream
verified window criterion. [Signed.log_saving](Bounds/LogBound.lean) gives the
quantitative bound for each fixed integer constant, including cases
outside the coprimality hypothesis of the qualitative criterion.

## Kernel replay

After building, `lake env lean --run Replay.lean` uses the replay
API shipped with Lean 4.28.0. [Replay.lean](Replay.lean) collects
the stored local constants, constructs another environment from the
external imports and 42 project modules, and sends the local declarations to
`Environment.replay'`. The checker also verifies that the target
environment starts with none of the selected names and ends with all
of them. This additional check uses the same Lean kernel. It does
not reprove the external dependencies or remove compiler trust from
native evaluation.

The driver merged 16 repeated theorem entries after checking equality.
It excluded 29 generated `_unsafe_rec` helpers. None of the 29 is a theorem.
This leaves
11,206 distinct entries. Of these, 1,237 are retained in the base and
9,969 from 616 modules are passed to replay. These counts include
constructors and recursors, which Lean's replay checks against those
produced by the inductive declarations.

An initial attempt to replay all local modules against just the external
imports stopped at the native decision in `Bounds.restart`. In the
reconstructed kernel environment, the interpreter did not find
`Bounds.restart._nativeDecide_1_1`. The standard build and axiom
audit do not encounter this issue. The final replay imports all nine
modules that contain native checks, including their 33 prerequisites.
They are checked by the usual build and included in the full axiom
audit. No replacement axioms or stand-ins for the native decisions
are used.
