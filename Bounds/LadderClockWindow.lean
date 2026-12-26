import Bounds.LadderClockRide

/-!
# Double counting with an early interval removed
-/

noncomputable section
namespace Bounds.Ride
open Real Density Finset Clock Resample Variable
open scoped Classical

variable {N M d s r z m : ℕ} {u v ε B δ : ℝ}

def earned (N d m z : ℕ) (u : ℝ) (T : Finset ℕ) (s : ℕ) :=
  ∑ t ∈ T, partMass N d m s (endAt N (d+m) z u) t

def missed (N d m z : ℕ) (u : ℝ) (T : Finset ℕ) (s : ℕ) :=
  ∑ t ∈ T, partMass N d m s (fun b y => ¬endAt N (d+m) z u b y) t

theorem earned_limit (sz : Size N d) (hu : 1≤u)
    (hm : Mix 4 B) {S T : Finset ℕ}
    (hs : S ⊆ range (30*d)) (ht : ∀ s ∈ S, ∀ t ∈ T, s+t < 30*d) :
    (∑ s ∈ S, prob d s * earned N d (9*d) z u T s) ≤
    1 - bad N z u + 3*exp (-u) + (↑(30*d:ℕ):ℝ)*(B/(↑(9*d:ℕ):ℝ)^4) := by
  let P := endAt N (d+9*d) z u
  have hd := sz.hd
  have hn := sz.hn
  have h := Resample.count (N:=N) (r:=d+9*d) (c:=0) (J:=span N) (S:=range (30*d))
    (P:=P) (Q:=fun x => Pass N z u x ∨ ¬ Peak.Early N d u x) (by omega)
    (fun b _ j hj => by simpa using fit_span hj)
    (fun b hb _ h => by
      have := mem_range.mp hb
      exact or_iff_not_imp_right.mpr (fun g => splice (not_not.mp g) (by omega) h))
  simp only [earned,mul_sum]
  apply le_trans (triangle (f:=fun s t => prob d s * partMass N d (9*d) s P t)
    (fun i j => mul_nonneg (prob_nn ..) (partMass_nn ..)) hs ht)
  apply le_trans (sum_le_sum fun b _ => per_clock hm hn hd le_rfl b P)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add_left
  have hh : mass N (Pass N z u) + mass N (fun x => ¬Pass N z u x) = N := by
    rw [mass_eq,mass_eq,←sum_add_distrib]
    trans ∑ _ ∈ range N, (1:ℝ)
    · exact sum_congr rfl fun x _ => by by_cases h : Pass N z u x <;> simp [h]
    simp
  have h₀ := Nat.cast_pos (α:=ℝ) |>.mpr hn
  simp only [div_eq_mul_inv,←sum_mul]
  rw [←div_eq_mul_inv,div_le_iff₀ h₀,bad,add_mul,sub_mul,div_mul_cancel₀ _ h₀.ne']
  apply (h.trans (mass_or ..)).trans
  linarith only [hh,Peak.early_mass sz hu]

theorem missed_limit (hm : 0 < m) (h : Balance N (nextN N d s) d s u v) {T : Finset ℕ}
    (ht : ∀ t ∈ T, (t:ℝ)+m ≤ log (nextN N d s) / 10) :
    missed N d m z u T s ≤ bad (nextN N d s) z v := by
  let M := nextN N d s
  let P := fun x => ¬Pass M z v x
  have h₀ := Resample.count (N:=M) (r:=m) (c:=d) (J:=fun t => span N (s+t)) (S:=T)
    (P:=fun t y => ¬endAt N (d+m) z u (s+t) y) (Q:=P) hm
    (fun _ _ _ hj => fit_next hj)
    (fun t h' _ hp hv => hp (drop h (ht t h') hv))
  simp only [missed,partMass,←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left h₀ (by unfold weight; positivity))
  change weight N d s * mass M P ≤ mass M P / M
  by_cases hM : M=0
  · simp [hM,mass]
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_of_le_one_left (mass_nonneg ..) (weight_le ..)

private theorem both (hN : 0 < N) (s t d m z : ℕ) (u : ℝ) :
    partMass N d m s (endAt N (d+m) z u) t +
    partMass N d m s (fun b y => ¬endAt N (d+m) z u b y) t =
    prob m t * ((2:ℝ)^(s+t) * span N (s+t) / N) := by
  unfold partMass prob weight
  rw [←mul_add,stack_total _ (fun t => endAt N (d+m) z u (s+t)),pow_add]
  field_simp

theorem budget (N d s z : ℕ) (u : ℝ) (sz : Size N d)
    (hg : 2*(d:ℝ)^3 ≤ 2^d) (hs : s ∈ good d 1)
    (ht : Full (9*d) 1 (1/(d:ℝ)^3)) :
    1 - 2/(d:ℝ)^3 ≤ earned N d (9*d) z u (good (9*d) 1) s +
                      missed N d (9*d) z u (good (9*d) 1) s := by
  have hc := clock_upper (9*d) 1
  unfold earned missed
  rw [←sum_add_distrib]
  have hm : ∀ t ∈ good (9*d) 1, s+t < 30*d := by
    intro t ht
    have := mem_range.mp (mem_filter.mp hs).1
    have := mem_range.mp (mem_filter.mp ht).1
    omega
  let T := good (9*d) 1
  apply le_trans (b:=(∑ t ∈ T, prob (9*d) t) * (1-1/(d:ℝ)^3))
  · rw [show 2/(d:ℝ)^3 = 2*(1/(d:ℝ)^3) by ring]
    change (∑ t ∈ T, prob (9*d) t) ≤ 1 at hc
    change 1-1/(d:ℝ)^3 ≤ ∑ t ∈ T, prob (9*d) t at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(d:ℝ)^3)]
  rw [sum_mul]
  refine sum_le_sum fun t h => ?_
  rw [both sz.hn]
  exact mul_le_mul_of_nonneg_left (span_good sz.bits sz.hd hg (hm t h)) (prob_nn ..)

theorem choose (sz : Size N d) (hu : 1 ≤ u)
    (hm : Mix 4 B) (hg : 2*(d:ℝ)^3 ≤ 2^d)
    (hf : Full d ε δ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ht : Full (9*d) 1 (1/(d:ℝ)^3)) (z : ℕ) :
    ∃ s ∈ good d ε, ∀ v : ℝ, Balance N (nextN N d s) d s u v →
      bad N z u ≤ bad (nextN N d s) z v + 3*exp (-u) + δ + (2+30*B/9^4)/(d:ℝ)^3 := by
  have hs : good d ε ⊆ range (30*d) := (filter_subset _ _).trans (range_mono (by omega))
  have hr : ∀ s ∈ good d ε, ∀ t ∈ good (9*d) 1, s+t < 30*d := by
    intro s hs t ht
    have := mem_range.mp (mem_filter.mp hs).1
    have := mem_range.mp (mem_filter.mp ht).1
    omega
  have hd := sz.hd
  obtain ⟨s,h₁,h₂⟩ := pick hd hε hf _ _ (earned_limit (z:=z) sz hu hm hs hr)
  refine ⟨s,h₁,?_⟩
  intro v hh
  have h₃ : s ∈ good d 1 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h₁
    exact mem_filter.mpr ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right hε' (by positivity))⟩
  have hpass : 1 - 2/(d:ℝ)^3 - bad (nextN N d s) z v ≤
      earned N d (9*d) z u (good (9*d) 1) s :=
    sub_le_iff_le_add.mpr ((budget N d s z u sz hg h₃ ht).trans
      (add_le_add_right (missed_limit (by omega) hh (fun _ hu => in_time sz.bits h₃ hu)) _))
  have hp : 0 ≤ bad (nextN N d s) z v := div_nonneg (Density.mass_nonneg ..) (by positivity)
  have hl : 1-2/(d:ℝ)^3-bad (nextN N d s) z v ≤ 1 := by
    linarith only [hp,show 0 ≤ 2/(d:ℝ)^3 by positivity]
  have hv := le_trans (le_min hpass hl) h₂
  have he : ((30*d:ℕ):ℝ) * (B/((9*d:ℕ):ℝ)^4) = (30*B/9^4)/(d:ℝ)^3 := by
    push_cast
    field_simp
  rw [he] at hv
  rw [add_div]
  linarith only [hv]

#print axioms choose
end Bounds.Ride
