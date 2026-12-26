# Related work and limits of the search

Checked during the 26 December 2026 session. These are source notes,
not a priority claim. Dates on newly announced results, proof status,
definitions of a step and density conventions all matter here.

## The relaxed problem

* [OEIS A127885](https://oeis.org/A127885) concerns the direction
  to 1. [A125731](https://oeis.org/A125731) concerns the other
  direction. See also [Alekseyev's 2015 MathOverflow question,
  answers and comments](https://mathoverflow.net/questions/216358/relaxed-collatz-3x1-conjecture).
  The obstruction from $-1$ to finite residue descent is old. See
  e.g. the discussion by aorq and Tao and
  [Tao's answer on affine moves](https://mathoverflow.net/a/431201).
* Our main external premise is
  [GPT-6.3 Astra, *On the Relaxed Collatz Conjecture*, pinned paper](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex)
  and [its Lean development](https://github.com/Leeham06972452/relaxed-collatz-conjecture/tree/c647b37ea852839c70535d32f80eba1755bf1cbe).
  This GPT-6.3 Astra work already gives qualitative reachability of
  every positive target prime to three. Its key quantitative input
  for us is Proposition 1.2, asserting existence at **specified**
  counts over a table of offset windows. See our
  [audit](audit/README.md) on the finite covers and the
  [Lean notes](../LEAN.md) on reuse.
* [Vjeran Crnjak's submission on A125731](https://github.com/lefttosolve2/open-math-agents/pull/368327),
  also reporting GPT-6.3 Astra, claims a related qualitative theorem
  including the other sign. See the
  [join theorem in the source](https://github.com/vjeranc/open-math-agents/blob/71c2a42c1dc6d566ce16c9ff19cb408452a8b3ec/proofs/oeis-a125731.lean#L1755-L1789).
  It uses $3x-1$ with both signs of the variable. We did not build
  that project or use its proofs. For background on ordinary
  $3x+d$ cycles, see [Kaneda](https://arxiv.org/abs/1010.6206).
  Our [signed-constant extension](reverse/universal.md) allows ups
  on even inputs.
* Searches by the relaxed problem name, both sequence numbers,
  shortest paths, step counts and $3x+c$ did not reveal the uniform
  asymptotic estimates, optimal typical speeds in the two directions
  or exception tradeoff in these notes. This is weak negative evidence,
  especially given the short time since the qualitative announcement.
  The supplied [earlier AI draft](initial/Proof.md) already contains
  the quadratic descent, two subquadratic arguments, a density-one
  upper bound and a necessary halving recurrence.

## Ordinary Collatz and the final relaxed suffix

* [Tao, arXiv:1909.03562v7](https://arxiv.org/abs/1909.03562v7)
  proves almost bounded values in logarithmic density. The analytic
  input used here is specifically his Section 7, in particular the
  nonnegative Fourier bound of Proposition 7.3. See
  [resampling.md](audit/resampling.md) for the joint clock argument
  and the scope of the deductions. The elementary relaxed speed and
  fixed-tolerance upper bounds need none of that analysis.
* Recent natural-density work includes Allikvere as described in
  [rStation 5](https://rstation.ai/problems/collatz/papers/5) and
  [6](https://rstation.ai/problems/collatz/papers/6), which present
  joint mixing and renewal arguments. See also
  [Mazur, v2](https://www.proofatlas.ai/papers/natural-density-log-time-collatz/Mazur_Natural_Density_Collatz_Orbits_in_Logarithmic_Time_v2.pdf)
  on reaching a diverging threshold with raw clock below $436\ln N$.
  Power tails for the minimum, Gaussian clocks, functional limits,
  synchronization and sharp deviations have important precursors.
  See [timed.md](audit/timed.md), [coupling.md](audit/coupling.md),
  [rate.md](audit/rate.md) and [the merge argument](recurrence/merge.md)
  for specific comparisons, including work attributed to Leen and
  Nashida. Some of these comparisons rely on reports in other papers
  since not all the original manuscripts were accessible.
  In particular compare [rStation 191](https://rstation.ai/problems/collatz/papers/191)
  and [424](https://rstation.ai/problems/collatz/papers/424) on
  translated intervals. The practical distinction here is between
  the clock for **one** ordinary-prefix policy and optimization over
  **all** relaxed paths with a given exception budget.
* Our use of Brownian last passage for very sparse exceptions is a
  separate question from a CLT for one orbit. See
  [the Brownian note](recurrence/brownian.md) for the random matrix
  inputs and normalization.

* For the sign convention on ordinary orbits and summability of
  reciprocal heights compare [Nikzad, Frinkle and Bagherzadeh](https://hexagonmath.org/pdf/2611.00033)
  and [the MathOverflow discussion](https://mathoverflow.net/questions/513539/is-it-known-that-a-divergent-collatz-trajectory-must-have-summable-reciprocals).
  The [charge comparison](recurrence/charge.md) needs a uniform
  bound for simple optimizers under arbitrary exception caps.
* For normal inputs to ordinary Collatz see the comparisons in
  [the normality note](audit/normal.md), including
  [rStation 40](https://rstation.ai/problems/collatz/papers/40).
  Our question concerns the best gain over all legal words.

## Diophantine context

* The fixed-dimensional Subspace Theorem in
  [Bilu, Theorem 2.3′](https://smf.emath.fr/sites/default/files/2024-10/AST317__sample.pdf)
  suffices in the historical draft. The optional
  [linear forms argument](bounds/lists.md) uses
  [Baker and Wüstholz](https://doi.org/10.1515/crll.1993.442.19).
  Neither is needed for [the best uniform bound](recurrence/moment.md).
* For another arithmetic question arising in Collatz, see
  [rStation 269](https://rstation.ai/problems/collatz/papers/269)
  and [283](https://rstation.ai/problems/collatz/papers/283/v1).
  They discuss quantitative Subspace Theorem estimates on chains in
  Tao's Fourier problem. They count exceptional subspaces and control
  how often one can occur at separated scales. The objects and drift
  conditions differ here. We found no direct deduction of a bound
  linear in the number of terms plus the input bit length.
* We also considered recent AI-assisted announcements including
  [OpenAI's Vojta preprint](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026)
  and [the exposition of Alpöge–Anonymous–Claude, §13](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/).
  The latter is a secondary guide to the Lean statements. The fixed
  geometric data in one approach and the rapid dimension growth of
  the explicit height threshold in the other leave a gap to the
  required uniformity. Merely making a threshold effective does not
  justify setting the dimension proportional to the bit length. We
  did not verify those developments and none is a premise here.
