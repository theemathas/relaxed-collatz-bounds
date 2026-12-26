# Checked lower bound for the limiting speed

[Bounds.SpeedCanonical](../../Bounds/SpeedCanonical.lean) proves
`91 < 258 * Bounds.Density.μ` and `4.425 < Bounds.Density.speed`.
Here $\mu$ is the infimum of the mean minimum up count per halving,
over finite dyadic horizons. The speed is
$(1+\mu)/(\ln 2-\mu\ln 3)$ for unit cost per operation.
The calculation refines the [length 30 estimate](../audit/canonical.md)
by extending the search to length 31 and retuning the weights.

## Argument

Encode words of length $n$ in binary, earliest operation first, with
$D=0$, $U=1$. The key $(a,b,c)$ denotes $(3^ax+c)/2^b$. Keep the
greatest word of each length with each key. Every prefix or suffix
of a kept word is kept, since replacing it by a larger equivalent
piece would increase the whole word without changing the key.
This needs only composition of affine maps. In particular the proof
does not need a converse to the implication from runs to maps.

The finite table attaches a binary suffix and a nonnegative integer
potential to each state. The start suffix is empty. Out of a positive
state each edge retains some suffix of the current label with its
edge bit appended. A zero state carries a larger word of the same
length with exactly the same key. Thus every kept word leads only
through positive states. With $d=67009/100000$, $u=43600/100000$,
the checker verifies on every positive state
$$
d V(s_D)+u V(s_U)\le V(s).
$$
Summing down the binary tree gives $\sum d^bu^a\le K$ on kept words
of *each* fixed length, with $K$ the root potential.

For each $x$ in $[0,2^b)$ choose a minimizing run through $b$ halvings
and the kept word representing its affine key. Two such residues
cannot use the same word, by invertibility of $3^a$ modulo $2^b$.
The minimum up count $A_b(x)$ is at most $b$, hence
$$
\sum_{0\le x<2^b}d^bu^{A_b(x)}\le (2b+1)K.
$$
For every $p>\mu$, eventually $\mathbb E A_b\le pb$ by the
[positive moment bound](../../Bounds/DensityExponential.lean)
and the exponential tangent inequality. Applying the same tangent
inequality to $\ln u$ gives $\exp(b(\ln(2d)+p\ln u))\le (2b+1)K$.
Thus $\ln(2d)+\mu\ln u\le 0$. The exact power comparison
$(2d)^{258}u^{91}>1$ gives the stated strict lower bound.

## Reproduction and trust

From the repository root after setting up the pinned Lean project,

```bash
bash research/speed/canonical.sh
lake build Bounds.SpeedCanonical
lake env lean --stdin <<'LEAN'
import Bounds.SpeedCanonical
open Bounds.SpeedCanonical
#print axioms pressure_of_check
#print axioms Pressure.bound
#print axioms lower_mean
#print axioms lower_speed
LEAN
```

The [generator](canonical.cpp) merges sorted lists of offsets, using
at most 18 ups and 31 total operations. At each tie it keeps the
larger code. It only emits a discarded suffix when the prefix ending
one letter earlier was kept. Prefix tree transitions from
[automaton.hpp](../audit/automaton.hpp) suggest edges. The potential
iteration starts at $10^{12}$ and takes integer quotients plus one
on nonrejecting states. This run produced 686,669 states, passed at
round 248, used about 2.2 GiB for the search and wrote a transient
24 MB file. Each row gives length, suffix, potential and two successor
indices. For zero potential the last two fields are replacement and zero.

The [checker](../../Bounds/SpeedCanonicalCheck.lean) tests local
constraints with Lean natural numbers on any parsed table. It needs
neither completeness of the search nor longest-suffix correctness of
the generated automaton. `pressure_of_check` and `Pressure.bound`
depend only on `propext`, `Classical.choice` and `Quot.sound`.
[SpeedCanonicalVerified](../../Bounds/SpeedCanonicalVerified.lean)
uses `native_decide` for the finite table. This contributes
`Lean.ofReduceBool` and `Lean.trustCompiler` to the numerical theorems.
No third-party code or generated input is included here.
