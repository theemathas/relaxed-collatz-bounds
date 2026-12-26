# Progress log, 26 December 2026

Clock times are UTC. Started at 02:21:54. Active research cutoff 05:06,
hard deadline 05:21:54. Started on branch `work` at `694c683`.
All work is local. Upstream remained an external dependency at
`c647b37ea852839c70535d32f80eba1755bf1cbe`.

* 02:22–02:30. Read the historical draft, upstream covering proof,
  Lean statements and verification code. Split work between independent
  review, Lean, recurrences and the sparse-sum argument. Auditors
  reproduced the finite results. Compiled the first conditional Lean
  descent theorem.
* 02:31–02:40. Derived the uniform offset bound, a density certificate
  with 24 bits of lookahead and matching sparse-exception lower constant,
  and an improved dimension reduction by discarding negligible terms.
  Compiled the full Lean quadratic proof, including the finite checks.
* 02:41–02:52. Related the full problem to the exponential growth of
  an extremal sequence. Checked that a sharper all-input conjecture
  fails at 17895. Verified the witness and exclusion criterion, including
  a separate run with a tighter cap. A weighted automaton gives a
  typical unrestricted lower coefficient above 4.4. Explored packing
  and high-degree determinant constructions.
* 02:53–03:03. Proved a further improvement by making lists of possible
  coefficients before choosing a row. The best current saving is a power
  of the logarithm of bit length. Compiled more Lean results including
  the extremal equivalence, forced halving count and offset estimate.

* 03:04–03:15. Added a joint-clock comparison by resampling on dyadic
  intervals, using Tao's Fourier argument. Obtained uniform bounds
  for all fixed positive moments of the cost of the final relaxed
  segment. Verified the additive-error formula in Lean. Derived and
  independently checked the interpolation argument saving a square
  root of the logarithm of bit length.
* 03:16–03:23. Verified the stronger logarithmic saving up to a factor
  of log log bit length via average divisibility of binomial minors.
  Continued work on irregular sample sets, products of polynomials
  and tensor versions of the determinant bound. Extended the remit
  to related arithmetic and probability results at the user's invitation.

* 03:24–03:33. Derived an auxiliary polynomial gap criterion.
  The missing real lower bound on a Taylor coefficient remains open.
  Strengthened ordinary prefix estimates, including a simultaneous
  coupling of block totals to independent sums.
* 03:34–03:45. Found a two-target restart argument. The exact
  1,024-row cover leaves just three possible bad rows with incompatible
  spacing. Counting many eligible starts in each successful block
  proves exponential lower deviations and existence of a limiting
  speed in natural density for optimal relaxed paths. Multiple
  independent mathematical checks and a second interval computation
  agreed.
* 03:46–03:51. Compiled the restart lemma in Lean, introducing one
  more native Boolean check. Derived limiting speeds for exception
  budgets and penalties and two-sided computability of the constants.
  Reviewed the two-sided valuation recurrence and the tilted transfer
  proof of moderate deviations for ordinary trajectories.
* 03:52–04:02. Investigated quantitative reverse reachability. A loop
  with four ups and seven halvings permits a smaller switching ratio.
  The initial bound on the new displacement left gaps in the cover.
  Tightening the local inequality to 12/5 and carrying more candidate
  words closed both checks. The resulting proof gives the same upper
  bound for every pair of positive endpoints with target prime to 3.
  Independently derived bounds of square-root order near zero exception
  budget are under review.

* 04:03–04:10. Independently replayed the reverse search. Extended
  the bounds to signed constants coprime to six by a rational lift.
  Moving a single halving among fixed ups gives a ternary restart
  lemma, hence a limit and two-sided computability for the typical
  optimum from a fixed source.
* 04:11–04:16. Audited the sharp small-budget proofs, including the
  Brownian last-passage law on unbiased bits, and the ordinary-prefix
  clock estimates. Recorded literature and scope. Tried extending the
  arithmetic argument with small-coefficient high-order zeros and
  partially specified determinants. The necessary nonvanishing or
  rank estimate is still missing.
* 04:17–04:23. Established a positive threshold above 0.23 exceptions
  per target bit for paths of logarithmic length from a fixed source.
  Compared pair distances with sums of two distances via 1. Proved
  a deterministic additive estimate for shortest nonempty loops
  using linear forms in logarithms. Sent the arguments for review.
  Reverse quadratic Lean formalization is also in progress.
* 04:24–04:35. Verified the pair and shortest-loop estimates.
  Compiled the full reverse quadratic Lean theorem and the signed
  orbit classification. Extended the typical and sparse-budget results
  to progressions. Applied exact word and policy certificates to bound
  the critical reverse rate strictly between 0.245 and 0.375 per bit.
* 04:36–04:48. Tested both valuation recurrences. Ruled out very long
  sparse blocks in certain exponent geometries using integer
  recurrences and a logarithmic forms estimate. Found an additive
  comparison for optimal counts at arbitrary hard exception caps and
  isolated a rank obstruction for sparse samples.
* 04:49–04:58. Found criteria on progressions for ordinary Collatz
  and fixed exception counts. Checked the negative lift through
  six exceptions. Studied slow digit prefixes and normal extensions,
  established a polynomial time obstruction below the reverse rate,
  and recorded a conditional reduction to polynomial rigidity.
  No uniform fixed power saving obtained.
* 04:59–05:01. Final reviews and sanitizer checks. Began a fresh
  build from an archive of the committed mathematical work and moved
  into consolidation at 05:01 UTC.
* From 05:01. Reproduced the initial output and recurrence samples,
  reran the main Lean build and axiom audit, checked upstream and
  historical files for changes, and prepared the handoff and local
  backup. No pushes or external publication.

## Second session

Started at 05:25:26 UTC on the same date, with an active cutoff of 11:09
and deadline 11:25:26. Pushed the first session's 84 individual
hashes after explicit approval. Verified origin/main at `d8c6ea6`.
New work stays on the local `work` branch. Count only compiled
Lean theorems toward the second session's results.

* 05:25–06:00. Replaced the external Subspace Theorem route by elementary
  elimination and worked up to quantitative savings. Formalized
  comparison results for paths with an exception cap. Began the
  ordinary and optimized density estimates.
* 06:00–06:45. Developed the local moment argument, entropy compression,
  the selectable geometric stride and the signed family extensions.
  Obtained a full factor of the logarithm of bit length in the
  uniform saving. Formalized the ordinary-prefix corollary.
* 06:45–07:13. Established the exact density speed by a tilted
  first-passage argument and checked the combined axiom audit.
  Shortened the required geometric sampling window to linear in
  the scale ratio. Sparse arithmetic with holes remains open.
* 07:13–07:28. Proved that finite rational certificates enclose
  the dyadic up rate to arbitrary accuracy. Verified a separate
  length 31 word certificate for the explicit lower coefficient
  4.425. Extended the lower-deviation theorem to priced exceptions.
  Developed a dual rank test from simultaneous near-integer multiples.
* 07:28–07:46. Proved density limits for fixed penalties and hard
  caps, a one-exception improvement and a converse via simultaneous
  ordinary trajectories. Combined them into the two-sided square-root
  theorem. Also proved deletion and compression lemmas for sparse jumps.
* 07:46–08:00. Audited the square-root law. Completed sound and complete
  weighted enclosure tests. Tried using high powers with prescribed
  coefficient holes and controlling clustered roots. Lean checked
  separate Wronskian and resultant lemmas. The parameter loss remains
  too large for a uniform improvement.
* 08:00–08:30. Proved a fixed-degree gap on selected scales, the
  weighted worst-case frontier, the uniform variable-budget lower
  bound, a two-adic interpolation estimate and sparse grid obstructions.
* 08:30–09:00. Completed the variable-degree Roth index and separation
  at all large scales, hence the frontier in every sufficiently long
  interval. Proved variable-budget upper bounds and a finite comparison
  recovering all cap thresholds on random lifts. Compiled the ordinary
  Collatz equivalence. Added a tensor obstruction.
* 09:00–09:16. Checked the extra-clock Fourier estimate and joint
  projection by binary pairs, binomial shifts and Parseval. Proved
  the integer orbit comparison and the resampling recursion, then
  bounded every moment of the shortest exceptional suffix.
* 09:16–09:32. Proved a uniform power tail for the ordinary minimum
  and stretched exponential moments including a logarithmic gain.
  Added the real interpolation estimate. Quantified paired Fourier
  decay with extra trits, then proved ordinary visits with square-root
  clock tolerance in arbitrary small ternary progressions. Started
  independent Lean regeneration in a fresh tree.
* 09:32–09:55. Proved the ordinary clock and simultaneous cap bounds,
  then the natural density of every exactly invariant set. Proved
  elementary explicit separation of powers of two and three and
  began the uniform slope and conditional probability arguments.
* 09:55–10:15. Proved uniform ternary visits, the local mixed-modulus
  speed law and the inverse-logarithmic rate for invariant sets.
  Finished a fresh build at `420cf83` after regenerating all four
  witnesses. Verified the polynomial comparison for low-tail counts.
* 10:15–10:30. Bounded the total comparison error across geometric
  crossings and averaged over available cut positions. Closed the
  contraction for a power rate in the conditional mean. Transferred
  this to typical optimum time. Proved Gaussian passage and policy
  laws, and quantitative convergence of the lower-tail pressure.
* 10:30–10:42. Proved profile tracking, its converse and the nested
  progression laws. Proved the Gaussian law with invariant labels,
  including total ordinary stopping time with unknown basin mass.
  Proved logarithmic error in the lower-tail exponent at every
  threshold and every prescribed prefix. All 3,841 build jobs
  succeeded. Started the integrated final axiom audit.
* 10:42–10:53. Extended the lower-tail theorem to tracking arbitrary
  curves with slopes up to the mean. Correcting counts on a small
  fraction of the bits keeps the error bounded over the full word.
  Proved matching exponential rates with arbitrarily small loss
  for straight lines. The combined build reached 3,850 jobs.
* 10:53–11:01. Checked quantifiers and proof-guide wording, added
  module coverage and audited the full declaration set, including
  private helpers. The first attempt at a separate kernel replay
  stopped at a native decision. Retried over the nine native
  modules and their prerequisites.
* 11:01–11:06. The second kernel replay succeeded for 9,969
  declarations from 616 modules over a base of 42 project modules
  and external dependencies. Both full dependency scans covered
  all 658 modules and produced identical output. The integrated
  report has 293 individual axiom checks. Active mathematical
  work ended at 10:53. The remaining time is for verification,
  packaging, test restoration and the final report.
