import Bounds.LadderTrackBand

/-!
# Gaussian fluctuations of ordinary first-passage times

Sample the integers 1 through N. The same Gaussian law holds for
requiring the time bound at every eligible target, and for requiring
it at just one target. In particular it holds for any one divergent
subpower threshold function, with no monotonicity assumption.
-/

noncomputable section
namespace Bounds.Track
open Real Density Finset Variable Plan Filter Normal ProbabilityTheory
open scoped Classical Topology

theorem simultaneous {Y : Band} (hy : Bands Y) (t : ℝ) :
    Tendsto (fun N : ℕ => mass N (fun i =>
      ∀ y ∈ Y N (i+1), By (i+1) y t) / N) atTop
      (𝓝 ((gaussianReal 0 variance).real (Set.Iic t))) := by
  apply law (P:=fun N x => ∀ y ∈ Y N x, By x y t) hy
  rintro N x ⟨y,h⟩
  exact ⟨id,fun hp => ⟨y,h,hp y h⟩⟩

theorem selectable {Y : Band} (hy : Bands Y) (t : ℝ) :
    Tendsto (fun N : ℕ => mass N (fun i =>
      ∃ y ∈ Y N (i+1), By (i+1) y t) / N) atTop
      (𝓝 ((gaussianReal 0 variance).real (Set.Iic t))) := by
  apply law (P:=fun N x => ∃ y ∈ Y N x, By x y t) hy
  rintro N x ⟨y,h⟩
  exact ⟨fun hp => ⟨y,h,hp y h⟩,id⟩

theorem individual_band {y : ℕ → ℝ} (hy : Tendsto y atTop atTop)
    (hs : Tendsto (fun n : ℕ => log (y n)/log n) atTop (𝓝 0)) :
    Bands (fun _ x => {y x}) := by
  intro u c r hc hr
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and
    ((hy.eventually (eventually_ge_atTop ((2:ℝ)^u))).and
      (hs.eventually (gt_mem_nhds hc))))
  have hn : Tendsto (fun N : ℕ => N*r) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hr
  filter_upwards [hn.eventually (eventually_ge_atTop (T:ℝ))] with N h
  apply le_trans (mass_mono (Q:=fun x => x<T) le_rfl ?_) ((mass_small N T).trans h)
  intro x hx hbad
  by_contra! h₀
  obtain ⟨hm,h₁,h₂⟩ := hT (x+1) (by omega)
  have hl : 0<log (x+1:ℕ) := log_pos (by exact_mod_cast (show 1<x+1 by omega))
  apply hbad
  refine ⟨Set.singleton_nonempty _,?_⟩
  intro v hv
  rw [show v = y (x+1) from hv]
  exact ⟨h₁,((div_lt_iff₀ hl).mp h₂).le.trans
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (Nat.cast_le.mpr (show x+1≤N from hx))) hc.le)⟩

theorem first_passage {y : ℕ → ℝ} (hy : Tendsto y atTop atTop)
    (hs : Tendsto (fun n : ℕ => log (y n)/log n) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun N : ℕ => mass N (fun i =>
      ∃ j : ℕ, Cross (y (i+1)) (i+1) j ∧
        (j:ℝ) ≤ rate*log ((i+1:ℕ)/y (i+1)) + t*√(log ((i+1:ℕ)/y (i+1)))) / N) atTop
      (𝓝 ((gaussianReal 0 variance).real (Set.Iic t))) := by
  simpa only [Set.mem_singleton_iff,forall_eq,By] using simultaneous (individual_band hy hs) t

#print axioms first_passage
#print axioms simultaneous
#print axioms selectable
end Bounds.Track
