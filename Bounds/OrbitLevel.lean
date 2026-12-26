import Bounds.Orbit

/-! Exponential tails in target bit length imply an exponential
moment for the least level attained within the physical clock. -/

noncomputable section
namespace Bounds.Resample
open Real Finset Density
open scoped Classical

def OddPower (C : ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ z N : ℕ, fail C z N ≤ K*exp (-c*z)

variable {C t : ℝ}

/-- An exponential moment on every initial interval of positive inputs. -/
def ExpMoment (f : ℕ → ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ N : ℕ, ∑ x ∈ Icc 1 N, exp (c*f x) ≤ K*N

theorem ordinary_power (hc : benchmark < C) (h : OddPower C) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ z N : ℕ,
      mass (N+1) (fun x => ¬ Meets C z x) ≤ K*N*exp (-c*z) := by
  obtain ⟨c,K,ht,hK,hu⟩ := h
  refine ⟨c,4*K,ht,by positivity,fun z N => (all_mass hc (by positivity) (hu z) N).trans ?_⟩
  exact le_of_eq (by ring)

private theorem step (t : ℝ) (n : ℕ) :
    exp (t*(n+1:ℝ)) = exp t * exp (t*n) := by rw [←exp_add]; ring_nf

private theorem drop (t : ℝ) (M : ℕ) :
    ∑ i ∈ range M, (exp t - 1) * exp (-t*i) ≤ exp t := by
  have hs (i : ℕ) : (exp t-1)*exp (-t*i) =
      exp t * exp (-t*i) - exp t * exp (-t*((↑(i+1:ℕ)):ℝ)) := by
    push_cast
    rw [←exp_add t (-t*((i:ℝ)+1)),show t+-t*((i:ℝ)+1) = -t*i by ring]
    ring
  simp_rw [hs]
  rw [sum_range_sub' (fun n : ℕ => exp t * exp (-t*n))]
  simp
  positivity

private theorem layer_exp (ht : 0 < t) (P : ℕ → Prop)
    {m M : ℕ} (hm : m ≤ M) (hu : ∀ i < m, P i) :
    exp (t*m) ≤ 1+∑ i ∈ range M, if P i then (exp t - 1)*exp (t*i) else 0 := by
  have hh : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  calc
    _ = 1+∑ i ∈ range m, (exp (t*↑(i+1:ℕ)) - exp (t*i)) := by
      rw [sum_range_sub (fun i : ℕ => exp (t*i))]
      simp
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [show (∑ i ∈ range m, (exp (t*↑(i+1:ℕ)) - exp (t*i))) =
          ∑ i ∈ range m, if P i then (exp t - 1)*exp (t*i) else 0 by
        refine sum_congr rfl fun i hi => ?_
        rw [if_pos (hu _ (mem_range.mp hi)),Nat.cast_succ,step]
        ring]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
        (fun _ _ _ => by split <;> positivity)

theorem exp_moment_of_tail {f : ℕ → ℕ} (P : ℕ → ℕ → Prop)
    (h : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ z N : ℕ,
      mass (N+1) (P z) ≤ K*N*exp (-c*z))
    (hu : ∀ z x, z < f x → P z x) : ExpMoment (fun x => f x) := by
  obtain ⟨c,K,hc',hK,hp⟩ := h
  let t := c/2
  have ht : 0 < t := by unfold t; positivity
  have hh : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  refine ⟨t,1+K*exp t,ht,by positivity,fun N => ?_⟩
  let M := (Icc 1 N).sup f
  let F := fun i x => if P i x then (exp t-1)*exp (t*(i:ℝ)) else 0
  have hf (i x) : 0 ≤ F i x := by unfold F; split <;> positivity
  have hsub : Icc 1 N ⊆ range (N+1) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hx).2)
  have hs (i : ℕ) : ∑ x ∈ Icc 1 N, F i x ≤ K*N*((exp t-1)*exp (-t*i)) := by
    calc
      _ ≤ ∑ x ∈ range (N+1), F i x := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf ..
      _ = mass (N+1) (P i)*((exp t-1)*exp (t*i)) := by
        rw [mass_eq,sum_mul]
        apply sum_congr rfl
        intro x _
        unfold F
        split <;> simp
      _ ≤ K*N*exp (-c*i)*((exp t-1)*exp (t*i)) :=
        mul_le_mul_of_nonneg_right (hp i N) (by positivity)
      _ = _ := by
        rw [show -t*i = -c*i+t*i by unfold t; ring,exp_add]
        ring
  calc
    _ ≤ ∑ x ∈ Icc 1 N, (1+∑ i ∈ range M, F i x) := by
      apply sum_le_sum
      intro x hx
      exact layer_exp ht (fun i => P i x) (le_sup (f:=f) hx)
        fun _ hi => hu _ x hi
    _ = (N:ℝ) + ∑ i ∈ range M, ∑ x ∈ Icc 1 N, F i x := by
      rw [sum_add_distrib,sum_comm (s:=Icc 1 N) (t:=range M)]
      simp [Nat.card_Icc]
    _ ≤ N + ∑ i ∈ range M, K*N*((exp t-1)*exp (-t*i)) :=
      add_le_add le_rfl (sum_le_sum fun i _ => hs i)
    _ ≤ _ := by
      rw [←mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (drop t M) (by positivity : (0:ℝ) ≤ K*N)]

theorem level_power (hc : benchmark < C) (h : OddPower C) :
    ExpMoment (fun x => level C x) :=
  exp_moment_of_tail (fun z x => ¬ Meets C z x) (ordinary_power hc h)
    (fun _ _ hi hm => (not_le_of_gt hi) (level_le hm))

#print axioms ordinary_power
#print axioms level_power

end Bounds.Resample
