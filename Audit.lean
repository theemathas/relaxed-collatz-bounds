import Lean.Util.CollectAxioms
import Bounds

open Bounds RelaxedCollatz

#print Step
#print Runs
#print Steps
#print tau
#check exact_length
#check tau_attained
#check tau_le
#check descent
#check quadratic
#check tau_quadratic

#print axioms Bounds.exact_length
#print axioms Bounds.descent_of_rules
#print axioms Bounds.quadratic_of_descent
#print axioms Bounds.loop_of_check
#print axioms Bounds.local_of_check
#print axioms Bounds.replace_of_check
#print axioms Bounds.loopRule
#print axioms Bounds.localRule
#print axioms Bounds.replaceRule
#print axioms Bounds.descent
#print axioms Bounds.quadratic
#print axioms Bounds.tau_quadratic

-- Independently specify each edge and the precise total-length bound.
example (x y : ℕ) :
    Step x y ↔ 0 < x ∧ (y = 3*x+1 ∨ (x%2=0 ∧ y=x/2)) := Iff.rfl

example : ∃ C : ℕ, ∀ x : ℕ, 2 ≤ x →
    ∃ n : ℕ, n ≤ C * (Nat.log 2 x)^2 ∧ Steps n x 1 := by
  obtain ⟨C,h⟩ := tau_quadratic
  exact ⟨C, fun x hx => ⟨tau x,h x hx,tau_attained (by omega)⟩⟩

-- Reject any proof dependency beyond the standard logical axioms and
-- Lean's native evaluation. A false flag excludes native trust.
run_cmd do
  let checks := [
      (``Bounds.Density.ordinary_of_quadratic,false), (``Bounds.Density.ordinary_finish,true),
      (``Bounds.Density.ordinary_prefix,true), (``Bounds.Density.tau_density,true),
      (``Bounds.ladder,false),
      (``Bounds.ladder_estimate,false),
      (``Bounds.Saving.optimize,false),
      (``Bounds.tau_saving,true),
      (``Bounds.steps_saving,true),
      (``Bounds.reverseProfiles,true),
      (``Bounds.reverseTau_subquadratic,true),
      (``Bounds.all_pairs_subquadratic,true),
      (``Bounds.reverseTau_saving,true),
      (``Bounds.all_pairs_saving,true),
      (``Bounds.Density.Drift.test_sound,false),
      (``Bounds.Density.Potential.sound,false),
      (``Bounds.Density.Drift.verified,true),
      (``Bounds.Density.Drift.tau_upper,true),
      (``Bounds.Density.elementary_lower,true),
      (``Bounds.Density.upper_speed,true),
      (``Bounds.Density.sparse_lower,false),
      (``Bounds.Density.sublinear_cap_lower,false),
      (``Bounds.Trade.reciprocal,true),
      (``Bounds.Trade.Route.count,false),
      (``Bounds.Trade.Route.loss_le,false),
      (``Bounds.Trade.reduce,false),
      (``Bounds.Trade.min_charge,false),
      (``Bounds.Trade.cost_formula,true),
      (``Bounds.Trade.simultaneous,true),
      (``Bounds.Trade.exact_above,true),
      (``Bounds.Trade.pareto,true),
      (``Bounds.Ladder.no_grid,false),
      (``Bounds.ladderMoment,false),
      (``Bounds.momentArithmetic,false),
      (``Bounds.Moment.choose,false),
      (``Bounds.Moment.transfer,false),
      (``Bounds.Signed.Blocks.transfer,false),
      (``Bounds.Signed.saving,true),
      (``Bounds.Signed.moment,true),
      (``Bounds.tau_moment,true),
      (``Bounds.all_pairs_moment,true),
      (``Bounds.Signed.Shape.transfer,false),
      (``Bounds.Signed.all_constants,true),
      (``Bounds.Signed.joint_lower,true),
      (``Bounds.Signed.joint_exception_lower,true),
      (``Bounds.ladderLog,false),
      (``Bounds.logInput,false),
      (``Bounds.LogSaving.transfer,false),
      (``Bounds.Signed.log_saving,true),
      (``Bounds.tau_log_saving,true),
      (``Bounds.steps_log_saving,true),
      (``Bounds.all_pairs_log_saving,true),
      (``Bounds.Ratio.avoid,false),
      (``Bounds.Ratio.stride_gap,false),
      (``Bounds.Ratio.stride_spread,false),
      (``Bounds.Ratio.extract,false),
      (``Bounds.spread,false),
      (``Bounds.Entropy.compression,false),
      (``Bounds.Entropy.sampled,false),
      (``Bounds.Entropy.sparse_rank,false),
      (``Bounds.Ratio.short_spread,false),
      (``Bounds.Ratio.short_gap,false),
      (``Bounds.Speed.many_rare,false),
      (``Bounds.Speed.cheap_window,false),
      (``Bounds.Speed.chunks,false),
      (``Bounds.Speed.busy_rare,false),
      (``Bounds.Speed.marks,true),
      (``Bounds.Speed.under_bound,true),
      (``Bounds.Speed.under_decay,true),
      (``Bounds.Density.lower_of_speed,true),
      (``Bounds.Density.speed_tails,true),
      (``Bounds.Density.typical_speed,true),
      (``Bounds.SpeedCanonical.pressure_of_check,false),
      (``Bounds.SpeedCanonical.Pressure.bound,false),
      (``Bounds.SpeedCanonical.lower_mean,true),
      (``Bounds.SpeedCanonical.lower_speed,true),
      (``Bounds.Entropy.short_rank,false),
      (``Bounds.Entropy.close_ranks,false),
      (``Bounds.Entropy.close_eq_of_stable,false),
      (``Bounds.Speed.Certificate.verify_sound,false),
      (``Bounds.Speed.Certificate.verify_complete,true),
      (``Bounds.Price.cheap_window,false),
      (``Bounds.Price.flat_rare,false),
      (``Bounds.Entropy.jump_rank,false),
      (``Bounds.Entropy.jump_count,false),
      (``Bounds.Price.μ_strict,false),
      (``Bounds.Price.μ_limit,false),
      (``Bounds.Price.speed_limit,false),
      (``Bounds.Price.under_bound,true),
      (``Bounds.Price.speed_tails,true),
      (``Bounds.Budget.feasible,false),
      (``Bounds.Budget.curve_below,false),
      (``Bounds.Budget.limit_zero,false),
      (``Bounds.Budget.speed_tails,true),
      (``Bounds.Budget.typical,true),
      (``Bounds.Coupling.variation,false),
      (``Bounds.Coupling.family,false),
      (``Bounds.Single.finite,false),
      (``Bounds.Single.gap_rate,false),
      (``Bounds.Aggregate.gain,false),
      (``Bounds.Budget.orders,false),
      (``Bounds.Single.hard_upper,true),
      (``Bounds.Entropy.sparse_prune,false),
      (``Bounds.Entropy.jump_profile,false),
      (``Bounds.Price.Certificate.verify_sound,false),
      (``Bounds.Price.Certificate.verify_complete,true),
      (``Bounds.Price.Certificate.interval_sound,false),
      (``Bounds.Price.Certificate.interval_complete,true),
      (``Bounds.Price.Certificate.budget_sound,false),
      (``Bounds.Price.Certificate.budget_complete,true),
      (``Bounds.Entropy.cluster,false),
      (``Bounds.Entropy.cluster_pow,false),
      (``Bounds.Ratio.cluster,false),
      (``Bounds.Ratio.cluster_stride,false),
      (``Bounds.wronskian_bound,false),
      (``Bounds.product_bound,false),
      (``Bounds.Wronskian.project,false),
      (``Bounds.Entropy.Padic.jet_bound,false),
      (``Bounds.Ridout.uni_card,false),
      (``Bounds.Ridout.upper,false),
      (``Bounds.Ridout.detect,false),
      (``Bounds.Ridout.intervals,false),
      (``Bounds.Ridout.separate_often,false),
      (``Bounds.Progression.residue,false),
      (``Bounds.Variable.lower,false),
      (``Bounds.Variable.simultaneous,false),
      (``Bounds.Progression.weighted_many,true),
      (``Bounds.Progression.tau_many,true),
      (``Bounds.Progression.weighted_worst,true),
      (``Bounds.Progression.tau_worst,true),
      (``Bounds.Progression.strict_numeric,true),
      (``Bounds.Progression.tau_worst_explicit,true),
      (``Bounds.Progression.frontier,true),
      (``Bounds.Progression.constrained,true),
      (``Bounds.Progression.sublinear_explicit,true),
      (``Bounds.Roth.index,false),
      (``Bounds.Roth.strong,false),
      (``Bounds.Roth.gap,false),
      (``Bounds.Roth.separate,false),
      (``Bounds.Roth.splits,false),
      (``Bounds.Roth.expansion,false),
      (``Bounds.Roth.auxiliary,false),
      (``Bounds.Ridout.multiplicity,false),
      (``Bounds.Entropy.Padic.bound,false),
      (``Bounds.Progression.intervals,true),
      (``Bounds.Progression.dyadic,true),
      (``Bounds.Prefix.search_spec,true),
      (``Bounds.Prefix.vote_spec,true),
      (``Bounds.Prefix.lower,true),
      (``Bounds.Prefix.finish,true),
      (``Bounds.Prefix.simultaneous,true),
      (``Bounds.Prefix.recover,true),
      (``Bounds.Prefix.ordinary_iff,false),
      (``Bounds.Prefix.collatz_iff,true),
      (``Bounds.Entropy.Grid.no_grid,false),
      (``Bounds.Entropy.Grid.sparse_support,false),
      (``Bounds.Variable.upper,true),
      (``Bounds.Tensor.obstruction,false),
      (``Bounds.Tao.fourier,false),
      (``Bounds.Tao.joint,false),
      (``Bounds.Resample.law,false),
      (``Bounds.Ordinary.visits,false),
      (``Bounds.Ordinary.levels,false),
      (``Bounds.Ordinary.endings,true),
      (``Bounds.Ordinary.exceptions_all,true),
      (``Bounds.Ordinary.visit_power,false),
      (``Bounds.Ordinary.level_exp,false),
      (``Bounds.Ordinary.ending_exp,true),
      (``Bounds.Ordinary.exception_exp,true),
      (``Bounds.Resample.suffix_bounds,true),
      (``Bounds.Resample.exceptions_iff,true),
      (``Bounds.Tao.decay,false),
      (``Bounds.Tao.extra_projected,false),
      (``Bounds.Progress.uniform,false),
      (``Bounds.Clock.odd_log,false),
      (``Bounds.Progress.strong,false),
      (``Bounds.Tensor.sparse_obstruction,false),
      (``Bounds.Entropy.Arch.bound,false),
      (``Bounds.Horizon.bound,true),
      (``Bounds.Horizon.law,true),
      (``Bounds.Wide.major,false),
      (``Bounds.Wide.power,false),
      (``Bounds.Entropy.Logs.bound,false),
      (``Bounds.Entropy.Logs.log_bound,false),
      (``Bounds.Clock.uniform,false),
      (``Bounds.Cap.bounds,true),
      (``Bounds.Limits.passage,false),
      (``Bounds.Limits.first_passage,false),
      (``Bounds.Limits.route,true),
      (``Bounds.Limits.ordinary,false),
      (``Bounds.Limits.caps,true),
      (``Bounds.Resample.bias,false),
      (``Bounds.Basin.uniform,false),
      (``Bounds.Basin.collatz_density,false),
      (``Bounds.Basin.dyadic_rate,false),
      (``Bounds.Basin.mixed,false),
      (``Bounds.Basin.decoupled,false),
      (``Bounds.Basin.parity_independent,false),
      (``Bounds.Rejoin.count_dvd,false),
      (``Bounds.Rejoin.averaged,true),
      (``Bounds.Rejoin.bias,true),
      (``Bounds.Rejoin.rate,true),
      (``Bounds.Rejoin.polynomial,true),
      (``Bounds.BasinMean.rate_of_averaged,false),
      (``Bounds.BasinMean.restart_rate,true),
      (``Bounds.BasinMean.prefix_rate,true),
      (``Bounds.BasinMean.tau_rate,true),
      (``Bounds.BasinMean.tau_expectation,true),
      (``Bounds.BasinMean.tau_moments,true),
      (``Bounds.BasinMean.tau_exponential,true),
      (``Bounds.BasinMean.ratio_moments,true),
      (``Bounds.BasinMean.laplace,true),
      (``Bounds.BasinMean.cdf_limit,true),
      (``Bounds.BasinMean.moderate,true),
      (``Bounds.BasinMean.pressure_growth,true),
      (``Bounds.BasinMean.certificates,true),
      (``Bounds.BasinMean.negative_iff,true),
      (``Bounds.BasinMean.restart_compare,true),
      (``Bounds.BasinMean.bounded_restart_pressure,true),
      (``Bounds.BasinMean.bounded_pressure,true),
      (``Bounds.BasinMean.integer_rate,true),
      (``Bounds.Steer.track,true),
      (``Bounds.Steer.infinite,true),
      (``Bounds.Steer.envelope,true),
      (``Bounds.Steer.spectrum,true),
      (``Bounds.Plan.precise,false),
      (``Bounds.Plan.mean,true),
      (``Bounds.Normal.CLT.individual,false),
      (``Bounds.Normal.score_clt,false),
      (``Bounds.Normal.gaussian,true),
      (``Bounds.Normal.policy_cdf,true),
      (``Bounds.Track.first_passage,false),
      (``Bounds.Track.simultaneous,false),
      (``Bounds.Track.selectable,false),
      (``Bounds.Tag.widen,false),
      (``Bounds.Tag.independent,false),
      (``Bounds.Track.independence,false),
      (``Bounds.Track.stop,false),
      (``Bounds.Track.ordinary,false),
      (``Bounds.Tally.joint,true),
      (``Bounds.Tally.Joint.cdf,true),
      (``Bounds.BasinMean.sharp_cdf,true),
      (``Bounds.BasinMean.conditional_cdf,true),
      (``Bounds.BasinMean.right_slope,true),
      (``Bounds.BasinMean.low_extensions,false),
      (``Bounds.Tube.concatenate,false),
      (``Bounds.BasinMean.profile_avg,false),
      (``Bounds.BasinMean.band,true),
      (``Bounds.BasinMean.uniform_band,true),
      (``Bounds.BasinMean.tube_upper,true),
      (``Bounds.BasinMean.corrective,true),
      (``Bounds.Tube.straight,true),
      (``Bounds.Tube.curved,true),
      (``Bounds.Compression.eliminate,false), (``Bounds.Compression.modular_count,false),
      (``Bounds.Compression.few_scales,false), (``Bounds.sparseBlocks,true),
      (``Bounds.runs_of_sparse,false), (``Bounds.subquadratic_of_sparse,true), (``Bounds.tau_subquadratic,true),
      (``Bounds.exact_length,false), (``Bounds.descent_of_rules,false),
      (``Bounds.tree_sound,false), (``Bounds.local_of_check,true),
      (``Bounds.loop_of_check,true), (``Bounds.replace_of_check,true),
      (``Bounds.descent,true), (``Bounds.quadratic,true),
      (``Bounds.tau_attained,true), (``Bounds.tau_le,true),
      (``Bounds.uniform_iff_growth,true), (``Bounds.descent_of_growth,false),
      (``Bounds.safe_iff,false), (``Bounds.Auxiliary.forced_lt,false),
      (``Bounds.Offset.bound_aux,false), (``Bounds.offset_bound,true),
      (``Bounds.Q_bound,true), (``Bounds.tau_from_Q,true),
      (``Bounds.Backward.menus_sound,true), (``Bounds.restart,true),
      (``Bounds.Inverse.descent,false), (``Bounds.Inverse.check_sound,false),
      (``Bounds.Inverse.cover_sound,false), (``Bounds.Inverse.loc,true),
      (``Bounds.Inverse.rep,true), (``Bounds.Inverse.quadratic,true),
      (``Bounds.Signed.translate,false), (``Bounds.Signed.denseClasses,false),
      (``Bounds.Signed.criterion,true), (``Bounds.Signed.reach_iff,true),
      (``Bounds.all_pairs_quadratic,true), (``Bounds.tau_quadratic,true)]
  -- Traverse the union of dependencies once within each trust level.
  -- Every root in a group has the same permitted axioms. Keep the
  -- individual #print axioms reports for inspecting specific proofs.
  let env ← Lean.getEnv
  for allowNative in [false, true] do
    let mut state : Lean.CollectAxioms.State := {}
    for (name, flag) in checks do
      if flag == allowNative then
        unless (env.checked.get.find? name).isSome do
          throwError "missing declaration {name}"
        let (_, nextState) := ((Lean.CollectAxioms.collect name).run env).run state
        state := nextState
        let unexpected := state.axioms.filter fun a =>
          !([``propext,``Classical.choice,``Quot.sound].contains a) &&
          !(allowNative && [`Lean.ofReduceBool,`Lean.trustCompiler].contains a)
        unless unexpected.isEmpty do
          throwError "{name} has additional assumptions {unexpected.toList}"

#print Bounds.Uniform
#print Bounds.Exponential
#check Bounds.uniform_iff_growth
#check Bounds.safe_iff
#check Bounds.Auxiliary.forced_lt
#print axioms Bounds.uniform_iff_growth
#print axioms Bounds.descent_of_growth
#print axioms Bounds.safe_iff
#print axioms Bounds.Auxiliary.forced_lt

-- An illustrative computation, outside the proofs.
#eval Bounds.Auxiliary.forced (2^20-1)

#check Bounds.offset_bound
#print axioms Bounds.Offset.bound_aux
#print axioms Bounds.offset_bound
#check Bounds.tau_from_Q
#print axioms Bounds.tau_from_Q

#check Bounds.restart
#print axioms Bounds.Backward.menus_sound
#print axioms Bounds.Backward.restart_of_test
#print axioms Bounds.restart

#check Bounds.Inverse.quadratic
#check Bounds.all_pairs_quadratic
#print axioms Bounds.Inverse.descent
#print axioms Bounds.Inverse.check_sound
#print axioms Bounds.Inverse.cover_sound
#print axioms Bounds.Inverse.loc
#print axioms Bounds.Inverse.rep
#print axioms Bounds.Inverse.quadratic
#print axioms Bounds.all_pairs_quadratic

example : ∃ C : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime y 3 →
    ∃ n : ℕ, n ≤ C * ((Nat.log 2 x)^2 + (Nat.log 2 y)^2) ∧ Steps n x y := by
  obtain ⟨C,h⟩ := all_pairs_quadratic
  refine ⟨C,?_⟩
  intro x y hx _ hy
  have hu : y%3 ≠ 0 := fun p =>
    Nat.prime_three.coprime_iff_not_dvd.mp hy.symm (Nat.dvd_of_mod_eq_zero p)
  obtain ⟨a,b,p,hh⟩ := h x y hx hu
  exact ⟨a+b,hh,runs_steps p hx⟩

#print Bounds.Signed.Path
#print Bounds.Signed.Orbit
#check Bounds.Signed.reach_iff
#print axioms Bounds.Signed.translate
#print axioms Bounds.Signed.denseClasses
#print axioms Bounds.Signed.criterion
#print axioms Bounds.Signed.reach_iff

example (c x y : ℤ) (hc : c.natAbs.Coprime 6) (hx : 0 < x) (hx' : 0 < 2*x+c)
    (hy : 0 < y) (hu : ¬3 ∣ y) :
    Bounds.Signed.Path c x y ↔ ∃ a b : ℕ, c ∣ 2^b*y - 3^a*x :=
  Bounds.Signed.reach_iff hc hx hx' hy hu

-- Uniform little-oh in bit length, stated independently in single steps.
#print axioms Bounds.Compression.eliminate
#print axioms Bounds.Compression.modular_count
#print axioms Bounds.Compression.few_scales
#print axioms Bounds.sparseBlocks
#print axioms Bounds.runs_of_sparse
#print axioms Bounds.subquadratic_of_sparse
#print axioms Bounds.tau_subquadratic
#check Bounds.tau_subquadratic

example : ∀ d : ℕ, ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ t : ℕ, Steps t x 1 ∧ d*t ≤ (Nat.log 2 x)^2 := by
  intro d
  obtain ⟨N,h⟩ := tau_subquadratic d
  exact ⟨N+1,fun x hx => ⟨tau x,tau_attained (by omega),h x (by omega)⟩⟩

-- Natural density, with operation counts and explicit exception placement.
#print Bounds.Density.Trace
#print Bounds.Density.OrdinaryFinish
#print Bounds.Density.Rare
#print Bounds.Density.ZeroDensity
#check Bounds.Density.ordinary_prefix
#check Bounds.Density.tau_density
#print axioms Bounds.Density.ordinary_of_quadratic
#print axioms Bounds.Density.ordinary_finish
#print axioms Bounds.Density.ordinary_prefix
#print axioms Bounds.Density.tau_density

-- Uniform forward saving and inverse little-oh.
#check Bounds.ladder
#check Bounds.steps_saving
#check Bounds.all_pairs_subquadratic
#print axioms Bounds.ladder
#print axioms Bounds.ladder_estimate
#print axioms Bounds.Saving.optimize
#print axioms Bounds.tau_saving
#print axioms Bounds.steps_saving
#print axioms Bounds.reverseProfiles
#print axioms Bounds.reverseTau_subquadratic
#print axioms Bounds.all_pairs_subquadratic

#check Bounds.all_pairs_saving
#print axioms Bounds.reverseTau_saving
#print axioms Bounds.all_pairs_saving

-- Density with arbitrary or sublinear exception budgets, and uniform Pareto paths.
#check Bounds.Density.Drift.tau_upper
#check Bounds.Density.sparse_lower
#check Bounds.Trade.reciprocal
#print axioms Bounds.Density.Drift.test_sound
#print axioms Bounds.Density.Potential.sound
#print axioms Bounds.Density.Drift.verified
#print axioms Bounds.Density.Drift.tau_upper
#print axioms Bounds.Density.elementary_lower
#print axioms Bounds.Density.upper_speed
#print axioms Bounds.Density.sparse_lower
#print axioms Bounds.Density.sublinear_cap_lower
#print axioms Bounds.Trade.reciprocal
#print axioms Bounds.Trade.Route.count
#print axioms Bounds.Trade.Route.loss_le

#print Bounds.Trade.Efficient
#print Bounds.Trade.MinCharge
#check Bounds.Trade.cost_formula
#check Bounds.Trade.simultaneous
#check Bounds.Trade.exact_above
#check Bounds.Trade.pareto
#print axioms Bounds.Trade.reduce
#print axioms Bounds.Trade.min_charge
#print axioms Bounds.Trade.cost_formula
#print axioms Bounds.Trade.simultaneous
#print axioms Bounds.Trade.exact_above
#print axioms Bounds.Trade.pareto

-- Stronger logarithmic saving in the size parameter.
#print Bounds.Signed.Counted
#check Bounds.Signed.saving
#check Bounds.Signed.moment
#check Bounds.ladderMoment
#check Bounds.tau_moment
#check Bounds.all_pairs_moment

example : ∃ C : ℕ, ∀ L x y, 0 < x → y%3 ≠ 0 →
    Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
    ∃ t, Steps t x y ∧ Nat.log 2 L*t ≤ C * (Nat.log 2 (Nat.log 2 L)+1) * L^2 := by
  obtain ⟨C,h⟩ := all_pairs_moment
  refine ⟨C,?_⟩
  intro L x y hx hy h₁ h₂
  obtain ⟨a,b,p,hp⟩ := h L x y hx hy h₁ h₂
  exact ⟨_,runs_steps p hx,hp⟩
#print axioms Bounds.Ladder.no_grid
#print axioms Bounds.ladderMoment
#print axioms Bounds.momentArithmetic
#print axioms Bounds.Moment.choose
#print axioms Bounds.Moment.transfer
#print axioms Bounds.Signed.Blocks.transfer
#print axioms Bounds.Signed.saving
#print axioms Bounds.Signed.moment
#print axioms Bounds.tau_moment
#print axioms Bounds.all_pairs_moment

-- Full log saving and the scope of uniformity in signed constants.
#print Bounds.Signed.Marked
#check Bounds.Signed.joint_lower
#check Bounds.Signed.joint_exception_lower
#check Bounds.ladderLog
#check Bounds.tau_log_saving
#check Bounds.steps_log_saving
#check Bounds.Signed.log_saving
#print axioms Bounds.Signed.Shape.transfer
#print axioms Bounds.Signed.all_constants
#print axioms Bounds.Signed.joint_lower
#print axioms Bounds.Signed.joint_exception_lower
#print axioms Bounds.ladderLog
#print axioms Bounds.logInput
#print axioms Bounds.LogSaving.transfer
#print axioms Bounds.Signed.log_saving
#print axioms Bounds.tau_log_saving
#print axioms Bounds.steps_log_saving
#print axioms Bounds.all_pairs_log_saving

-- A necessary low-rank configuration for long sparse expansions.
#check Bounds.Ratio.stride_gap
#check Bounds.Entropy.compression
#check Bounds.Entropy.sparse_rank
#print axioms Bounds.Ratio.avoid
#print axioms Bounds.Ratio.stride_gap
#print axioms Bounds.Ratio.stride_spread
#print axioms Bounds.Ratio.extract
#print axioms Bounds.spread
#print axioms Bounds.Entropy.compression
#print axioms Bounds.Entropy.sampled
#print axioms Bounds.Entropy.sparse_rank

-- Tilted first passages and both tails of the exact typical speed.
#print Bounds.Density.μ
#print Bounds.Density.speed
#print Bounds.Density.ZeroDensity
#print Bounds.Density.Rare
#check Bounds.Speed.under_decay
#check Bounds.Density.speed_tails
#check Bounds.Density.typical_speed
#check Bounds.Ratio.short_gap
#print axioms Bounds.Ratio.short_spread
#print axioms Bounds.Ratio.short_gap
#print axioms Bounds.Speed.many_rare
#print axioms Bounds.Speed.cheap_window
#print axioms Bounds.Speed.chunks
#print axioms Bounds.Speed.busy_rare
#print axioms Bounds.Speed.marks
#print axioms Bounds.Speed.under_bound
#print axioms Bounds.Speed.under_decay
#print axioms Bounds.Density.lower_of_speed
#print axioms Bounds.Density.speed_tails
#print axioms Bounds.Density.typical_speed

#check Bounds.SpeedCanonical.lower_speed
#print axioms Bounds.SpeedCanonical.pressure_of_check
#print axioms Bounds.SpeedCanonical.Pressure.bound
#print axioms Bounds.SpeedCanonical.lower_mean
#print axioms Bounds.SpeedCanonical.lower_speed

#check Bounds.Speed.Certificate.verify_complete
#print axioms Bounds.Entropy.short_rank
#print axioms Bounds.Entropy.close_ranks
#print axioms Bounds.Entropy.close_eq_of_stable
#print axioms Bounds.Speed.Certificate.verify_sound
#print axioms Bounds.Speed.Certificate.verify_complete
#print axioms Bounds.Price.cheap_window
#print axioms Bounds.Price.flat_rare

#check Bounds.Budget.typical
#check Bounds.Budget.speed_tails
#check Bounds.Price.speed_tails
#print axioms Bounds.Entropy.jump_rank
#print axioms Bounds.Entropy.jump_count
#print axioms Bounds.Price.μ_strict
#print axioms Bounds.Price.μ_limit
#print axioms Bounds.Price.speed_limit
#print axioms Bounds.Price.under_bound
#print axioms Bounds.Price.speed_tails
#print axioms Bounds.Budget.feasible
#print axioms Bounds.Budget.curve_below
#print axioms Bounds.Budget.limit_zero
#print axioms Bounds.Budget.speed_tails
#print axioms Bounds.Budget.typical

#check Bounds.Budget.orders
#print axioms Bounds.Coupling.variation
#print axioms Bounds.Coupling.family
#print axioms Bounds.Single.finite
#print axioms Bounds.Single.gap_rate
#print axioms Bounds.Aggregate.gain
#print axioms Bounds.Budget.orders
#print axioms Bounds.Single.hard_upper

#check Bounds.Price.Certificate.budget_complete
#print axioms Bounds.Entropy.sparse_prune
#print axioms Bounds.Entropy.jump_profile
#print axioms Bounds.Price.Certificate.verify_sound
#print axioms Bounds.Price.Certificate.verify_complete
#print axioms Bounds.Price.Certificate.interval_sound
#print axioms Bounds.Price.Certificate.interval_complete
#print axioms Bounds.Price.Certificate.budget_sound
#print axioms Bounds.Price.Certificate.budget_complete
#print axioms Bounds.Entropy.cluster
#print axioms Bounds.Entropy.cluster_pow
#print axioms Bounds.Ratio.cluster
#print axioms Bounds.Ratio.cluster_stride
#print axioms Bounds.wronskian_bound
#print axioms Bounds.product_bound

#check Bounds.Progression.frontier
#check Bounds.Progression.tau_worst_explicit
#check Bounds.Progression.sublinear_explicit
#check Bounds.Ridout.intervals
#check Bounds.Variable.simultaneous
#print axioms Bounds.Wronskian.project
#print axioms Bounds.Entropy.Padic.jet_bound
#print axioms Bounds.Ridout.uni_card
#print axioms Bounds.Ridout.upper
#print axioms Bounds.Ridout.detect
#print axioms Bounds.Ridout.intervals
#print axioms Bounds.Ridout.separate_often
#print axioms Bounds.Progression.residue
#print axioms Bounds.Variable.lower
#print axioms Bounds.Variable.simultaneous
#print axioms Bounds.Progression.weighted_many
#print axioms Bounds.Progression.tau_many
#print axioms Bounds.Progression.weighted_worst
#print axioms Bounds.Progression.tau_worst
#print axioms Bounds.Progression.strict_numeric
#print axioms Bounds.Progression.tau_worst_explicit
#print axioms Bounds.Progression.frontier
#print axioms Bounds.Progression.constrained
#print axioms Bounds.Progression.sublinear_explicit

#check Bounds.Roth.index
#print Bounds.Roth.Index
#check Bounds.Roth.gap
#check Bounds.Progression.intervals
#check Bounds.Entropy.Padic.bound
#print axioms Bounds.Roth.index
#print axioms Bounds.Roth.strong
#print axioms Bounds.Roth.gap
#print axioms Bounds.Roth.separate
#print axioms Bounds.Roth.splits
#print axioms Bounds.Roth.expansion
#print axioms Bounds.Roth.auxiliary
#print axioms Bounds.Ridout.multiplicity
#print axioms Bounds.Entropy.Padic.bound
#print axioms Bounds.Progression.intervals
#print axioms Bounds.Progression.dyadic

#check Bounds.Prefix.recover
#check Bounds.Prefix.collatz_iff
#print Bounds.Prefix.ordinary
#check Bounds.Variable.upper
#check Bounds.Entropy.Grid.sparse_support
#print axioms Bounds.Prefix.search_spec
#print axioms Bounds.Prefix.vote_spec
#print axioms Bounds.Prefix.lower
#print axioms Bounds.Prefix.finish
#print axioms Bounds.Prefix.simultaneous
#print axioms Bounds.Prefix.recover
#print axioms Bounds.Prefix.ordinary_iff
#print axioms Bounds.Prefix.collatz_iff
#print axioms Bounds.Entropy.Grid.no_grid
#print axioms Bounds.Entropy.Grid.sparse_support
#print axioms Bounds.Variable.upper
#print axioms Bounds.Tensor.obstruction

#check Bounds.Ordinary.visit_power
#print Bounds.Resample.Meets
#print Bounds.Resample.ExpMoment
#print Bounds.Resample.stretch
#check Bounds.Ordinary.exception_exp
#check Bounds.Resample.suffix_spec
#check Bounds.Progress.uniform
#print Bounds.Progress.StrongLaw
#check Bounds.Entropy.Arch.bound
#print axioms Bounds.Tao.fourier
#print axioms Bounds.Tao.joint
#print axioms Bounds.Resample.law
#print axioms Bounds.Ordinary.visits
#print axioms Bounds.Ordinary.levels
#print axioms Bounds.Ordinary.endings
#print axioms Bounds.Ordinary.exceptions_all
#print axioms Bounds.Ordinary.visit_power
#print axioms Bounds.Ordinary.level_exp
#print axioms Bounds.Ordinary.ending_exp
#print axioms Bounds.Ordinary.exception_exp
#print axioms Bounds.Resample.suffix_bounds
#print axioms Bounds.Resample.exceptions_iff
#print axioms Bounds.Tao.decay
#print axioms Bounds.Tao.extra_projected
#print axioms Bounds.Progress.uniform
#print axioms Bounds.Clock.odd_log
#print axioms Bounds.Progress.strong
#print axioms Bounds.Tensor.sparse_obstruction
#print axioms Bounds.Entropy.Arch.bound

#print Bounds.Horizon.target
#print Bounds.Wide.miss
#print Bounds.Cap.Both
#print Bounds.Clock.Accurate
#print Bounds.Basin.Stable
#print axioms Bounds.Horizon.bound
#print axioms Bounds.Horizon.law
#print axioms Bounds.Wide.major
#print axioms Bounds.Wide.power
#print axioms Bounds.Entropy.Logs.bound
#print axioms Bounds.Entropy.Logs.log_bound
#print axioms Bounds.Clock.uniform
#print axioms Bounds.Cap.bounds
#print axioms Bounds.Limits.passage
#print axioms Bounds.Limits.first_passage
#print axioms Bounds.Limits.route
#print axioms Bounds.Limits.ordinary
#print axioms Bounds.Limits.caps
#print axioms Bounds.Resample.bias
#print axioms Bounds.Basin.uniform
#print axioms Bounds.Basin.collatz_density
#print axioms Bounds.Basin.dyadic_rate
#print axioms Bounds.Basin.mixed
#print axioms Bounds.Basin.decoupled
#print axioms Bounds.Basin.parity_independent

#print Bounds.BasinMean.Averaged
#print Bounds.BasinMean.inc
#print Bounds.BasinMean.pressure
#print Bounds.BasinMean.envelope
#print Bounds.Steer.Word
#print Bounds.Steer.cost
#print Bounds.Steer.Profile
#print Bounds.Steer.prediction
#print Bounds.Basin.ReachesOne
#print Bounds.Tally.Joint
#print axioms Bounds.Rejoin.count_dvd
#print axioms Bounds.Rejoin.averaged
#print axioms Bounds.Rejoin.bias
#print axioms Bounds.Rejoin.rate
#print axioms Bounds.Rejoin.polynomial
#print axioms Bounds.BasinMean.rate_of_averaged
#print axioms Bounds.BasinMean.restart_rate
#print axioms Bounds.BasinMean.prefix_rate
#print axioms Bounds.BasinMean.tau_rate
#print axioms Bounds.BasinMean.tau_expectation
#print axioms Bounds.BasinMean.tau_moments
#print axioms Bounds.BasinMean.tau_exponential
#print axioms Bounds.BasinMean.ratio_moments
#print axioms Bounds.BasinMean.laplace
#print axioms Bounds.BasinMean.cdf_limit
#print axioms Bounds.BasinMean.moderate
#print axioms Bounds.BasinMean.pressure_growth
#print axioms Bounds.BasinMean.certificates
#print axioms Bounds.BasinMean.negative_iff
#print axioms Bounds.BasinMean.restart_compare
#print axioms Bounds.BasinMean.bounded_restart_pressure
#print axioms Bounds.BasinMean.bounded_pressure
#print axioms Bounds.BasinMean.integer_rate
#print axioms Bounds.Steer.track
#print axioms Bounds.Steer.infinite
#print axioms Bounds.Steer.envelope
#print axioms Bounds.Steer.spectrum
#print axioms Bounds.Plan.precise
#print axioms Bounds.Plan.mean
#print axioms Bounds.Normal.CLT.individual
#print axioms Bounds.Normal.score_clt
#print axioms Bounds.Normal.gaussian
#print axioms Bounds.Normal.policy_cdf
#print axioms Bounds.Track.first_passage
#print axioms Bounds.Track.simultaneous
#print axioms Bounds.Track.selectable
#print axioms Bounds.Tag.widen
#print axioms Bounds.Tag.independent
#print axioms Bounds.Track.independence
#print axioms Bounds.Track.stop
#print axioms Bounds.Track.ordinary
#print axioms Bounds.Tally.joint
#print axioms Bounds.Tally.Joint.cdf
#print axioms Bounds.BasinMean.sharp_cdf
#print axioms Bounds.BasinMean.conditional_cdf
#print axioms Bounds.BasinMean.right_slope
#print axioms Bounds.BasinMean.low_extensions

#print Bounds.Tube.massAt
#print Bounds.BasinMean.count
#check Bounds.Tube.straight
#check Bounds.Tube.curved
#print axioms Bounds.Tube.concatenate
#print axioms Bounds.BasinMean.profile_avg
#print axioms Bounds.BasinMean.band
#print axioms Bounds.BasinMean.uniform_band
#print axioms Bounds.BasinMean.tube_upper
#print axioms Bounds.BasinMean.corrective
#print axioms Bounds.Tube.straight
#print axioms Bounds.Tube.curved
