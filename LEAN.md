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
```

`setup-lean.sh` checks the upstream revision and links its directory and
installed dependencies. No upstream source or data are vendored. Avoid
`lake clean` or updating shared dependencies through these links.

`lean-certificates.sh` generates two untracked text files in `.lake/inputs`.
The search takes several minutes here. It reuses the original generators
under [research/audit](research/audit/) and packs repeated witness rows
with [pack-lean.py](pack-lean.py). Run this step once per checkout and again
if changing the generators. After changing either generated file, force
recompilation of the affected `*Verified.lean` module, for example by
moving the project's own `.lake/build` aside before the next build.
Lake may otherwise reuse a cached module despite changes to `include_str`
inputs. Neither generating nor parsing a witness is a trusted proof step.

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

There are three uses of `native_decide` here, in
[LocalVerified](Bounds/LocalVerified.lean), [Loops](Bounds/Loops.lean)
and [ReplaceVerified](Bounds/ReplaceVerified.lean). The external library
also uses it in `RelaxedCollatz.Verified`. This requires trust in Lean's
native compiler and runtime for closed Boolean decisions. The soundness
theorems work for arbitrary certificates. They use the already-verified
upstream criterion, so their transitive dependencies include that native
check. No `sorry`, custom axioms or admitted proofs are used.

[Audit.lean](Audit.lean) prints definitions, theorem types and axiom
dependencies. It rejects additional axioms. The final declarations use
`propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and
`Lean.trustCompiler`. The descent proof abstracted over three path rules,
`descent_of_rules`, uses only the first three.
