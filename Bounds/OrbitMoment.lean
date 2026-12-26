import Bounds.Orbit

/-! Uniform natural moments from uniform polynomial tail estimates.
A single finite sum suffices, since the input interval is finite. -/

noncomputable section
namespace Bounds.Resample
open Real Finset Density
open scoped Classical

def Moments (f : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, ∑ x ∈ Icc 1 N, (f x:ℝ)^p ≤ B*N

variable {f g : ℕ → ℕ} {C : ℝ}

theorem Moments.mono (h : Moments g) (hl : ∀ x : ℕ, 0 < x → f x ≤ g x) : Moments f := by
  intro p
  obtain ⟨B,hB,hu⟩ := h p
  refine ⟨B,hB,fun N => le_trans (sum_le_sum fun x hx => ?_) (hu N)⟩
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hl x (mem_Icc.mp hx).1)) _

theorem Moments.square (h : Moments f) {K : ℕ} (hK : 0 < K) :
    Moments (fun x => K*(f x)^2) := by
  intro p
  obtain ⟨B,hB,hu⟩ := h (2*p)
  refine ⟨(K:ℝ)^p*B,by positivity,fun N => ?_⟩
  simp only [Nat.cast_mul,Nat.cast_pow,mul_pow,←pow_mul,←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu _) (by positivity)

private theorem telescope (M : ℕ) :
    ∑ i ∈ range M, ((i:ℝ)+1)⁻¹^2 ≤ 2 := by
  let u := fun i : ℕ => 2/((i:ℝ)+1)
  calc
    _ ≤ ∑ i ∈ range M, (u i - u (i+1)) := by
      apply sum_le_sum
      intro i _
      unfold u
      push_cast
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    _ = u 0 - u M := sum_range_sub' u M
    _ ≤ 2 := by
      have : 0 ≤ u M := by unfold u; positivity
      have : u 0 = 2 := by simp [u]
      linarith

private theorem layer (p : ℕ) (P : ℕ → Prop) {m M : ℕ} (hm : m ≤ M)
    (h : ∀ i < m, P i) :
    (m:ℝ)^p ≤ 1+∑ i ∈ range M, if P i then ((i:ℝ)+1)^p else 0 := by
  have ht (i : ℕ) : 0 ≤ if P i then ((i:ℝ)+1)^p else 0 := by split <;> positivity
  cases m with
  | zero =>
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => ht _)
    simpa only [one_pow] using pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) 0)
      (by norm_num : (↑(0:ℕ):ℝ) ≤ 1) p
  | succ m =>
    have h₁ := single_le_sum (f:=fun i => if P i then ((i:ℝ)+1)^p else 0)
      (fun _ _ => ht _) (mem_range.mpr (show m < M by omega))
    dsimp only at h₁
    rw [if_pos (h m (by omega))] at h₁
    push_cast
    linarith only [h₁]

theorem moments_of_tail (P : ℕ → ℕ → Prop)
    (h : ∀ A : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ z N : ℕ, mass (N+1) (P z) ≤ K*N/(z+1:ℝ)^A)
    (hu : ∀ z x, z < f x → P z x) : Moments f := by
  intro p
  obtain ⟨K,hK,hp⟩ := h (p+2)
  refine ⟨1+2*K,by positivity,fun N => ?_⟩
  let M := (Icc 1 N).sup f
  let F := fun i x => if P i x then ((i:ℝ)+1)^p else 0
  have hf (i x) : 0 ≤ F i x := by unfold F; split <;> positivity
  have hsub : Icc 1 N ⊆ range (N+1) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hx).2)
  have hs (i : ℕ) : ∑ x ∈ Icc 1 N, F i x ≤ K*N*((i:ℝ)+1)⁻¹^2 := by
    calc
      _ ≤ ∑ x ∈ range (N+1), F i x := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf ..
      _ = mass (N+1) (P i)*((i:ℝ)+1)^p := by
        rw [mass_eq,sum_mul]
        apply sum_congr rfl
        intro x _
        unfold F
        split <;> simp
      _ ≤ (K*N/(i+1:ℝ)^(p+2))*((i:ℝ)+1)^p :=
        mul_le_mul_of_nonneg_right (hp i N) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  calc
    _ ≤ ∑ x ∈ Icc 1 N, (1+∑ i ∈ range M, F i x) := by
      apply sum_le_sum
      intro x hx
      exact layer p (fun i => P i x) (le_sup (f:=f) hx) fun i hi => hu i x hi
    _ = (N:ℝ) + ∑ i ∈ range M, ∑ x ∈ Icc 1 N, F i x := by
      rw [sum_add_distrib,sum_comm (s:=Icc 1 N) (t:=range M)]
      simp [Nat.card_Icc]
    _ ≤ N + ∑ i ∈ range M, K*N*((i:ℝ)+1)⁻¹^2 :=
      add_le_add le_rfl (sum_le_sum fun i _ => hs i)
    _ ≤ _ := by
      rw [←mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (telescope M) (by positivity : (0:ℝ) ≤ K*N)]

theorem level_moments (hc : Density.benchmark < C) (h : OddTail C) :
    Moments (level C) :=
  moments_of_tail (fun z x => ¬ Meets C z x) (ordinary_tail hc h)
    (fun _ _ hi hm => (not_le_of_gt hi) (level_le hm))

#print axioms level_moments

end Bounds.Resample
