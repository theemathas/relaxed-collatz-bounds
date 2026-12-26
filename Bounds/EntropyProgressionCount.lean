import Bounds.ProgressionUniform

/-! Count a long binary-suffix progression inside an arbitrary
integer interval. The ceiling defining the suffix width has bounded
increments, so a progression of comparable total range always exists. -/

noncomputable section
namespace Bounds.Progression
open Real Finset Filter Density
open scoped Classical

variable {θ : ℝ} {N H B M : ℕ} {P : ℕ → Prop}

private lemma start_inj (B : ℕ) : Function.Injective (start B) := by
  intro x y h
  unfold start at h
  have hx : 0 < 2^B*(x+1) := by positivity
  have hy : 0 < 2^B*(y+1) := by positivity
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^B)
    (show 2^B*(x+1) = 2^B*(y+1) by omega)
  omega

/-- Charge each full slot of width 2^B either to a failure in the
whole progression or to a success inside the specified interval. -/
theorem count_slots (h : N+H ≤ 2^(B+M)) (P : ℕ → Prop) :
    (H:ℝ) ≤ (2:ℝ)^B * (1 + mass (2^M) (fun y => P (start B y)) +
      (((Ico N (N+H)).filter (fun x => ¬P x)).card:ℝ)) := by
  let Q := 2^B
  let S := Ico (N/Q) ((N+H)/Q)
  let E := (range (2^M)).filter (fun y => P (start B y))
  let G := (Ico N (N+H)).filter (fun x => ¬P x)
  have hQ : 0 < Q := by unfold Q; positivity
  have hcard : (S \ E).card ≤ G.card := by
    refine card_le_card_of_injOn (start B) ?_ (start_inj B).injOn
    intro y hy
    obtain ⟨hy,he⟩ := mem_sdiff.mp (mem_coe.mp hy)
    obtain ⟨hy₀,hy₁⟩ := mem_Ico.mp hy
    have h₀ : N < Q*(y+1) :=
      (Nat.lt_mul_div_succ N hQ).trans_le (Nat.mul_le_mul_left _ (by omega))
    have h₁ : Q*(y+1) ≤ N+H :=
      (Nat.mul_le_mul_left _ hy₁).trans (Nat.mul_div_le _ _)
    have hy' : y < 2^M := by
      rw [pow_add] at h
      exact Nat.le_of_mul_le_mul_left (h₁.trans h) hQ
    have hx : start B y ∈ Ico N (N+H) := by
      change Q*(y+1)-1 ∈ Ico N (N+H)
      rw [mem_Ico]
      omega
    exact mem_coe.mpr (mem_filter.mpr ⟨hx,fun hp =>
      he (mem_filter.mpr ⟨mem_range.mpr hy',hp⟩)⟩)
  have hS : S.card ≤ E.card + G.card := by
    have hl := card_sdiff_add_card_inter S E
    have hu : (S ∩ E).card ≤ E.card := card_le_card inter_subset_right
    omega
  have hH : H ≤ Q*(S.card+1) := by
    have hl := Nat.mul_div_le N Q
    have hu := Nat.lt_mul_div_succ (N+H) hQ
    have hd : (N+H)/Q = S.card + N/Q := by
      unfold S
      rw [Nat.card_Ico,Nat.sub_add_cancel (Nat.div_le_div_right (by omega))]
    rw [hd,add_right_comm,mul_add] at hu
    omega
  have hn := hH.trans (Nat.mul_le_mul_left Q
    (show S.card+1 ≤ 1 + E.card + G.card by omega))
  unfold mass
  exact_mod_cast hn

theorem comparable_scale (ht : 0 < θ) (ht' : θ < 1) (T : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ M ≥ T,
      2*N ≤ 2^(width θ M+M) ∧
      2^(width θ M+M) ≤ 2^(⌈θ/(1-θ)⌉₊+2)*N := by
  let a := θ/(1-θ)
  have ha : 0 < a := div_pos ht (sub_pos.mpr ht')
  filter_upwards [eventually_ge_atTop (2^(width θ T+T))] with N hN
  have he : ∃ M : ℕ, 2*N ≤ 2^(width θ M+M) :=
    ⟨2*N,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  let M := Nat.find he
  have hlo : 2*N ≤ 2^(width θ M+M) := Nat.find_spec he
  have hm : T < M := by
    by_contra! hh
    have hw : width θ M ≤ width θ T := Nat.ceil_le.mpr
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hh : (M:ℝ) ≤ T) ha.le).trans
        (Nat.le_ceil _))
    have := (hlo.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add hw hh))).trans hN
    have : 0 < N := lt_of_lt_of_le (by positivity) hN
    omega
  refine ⟨M,hm.le,hlo,?_⟩
  let m := M-1
  have h₀ : 2^(width θ m+m) < 2*N :=
    lt_of_not_ge (Nat.find_min he (show m < M by unfold m; omega))
  have hw : width θ M ≤ width θ m + ⌈a⌉₊ := by
    change ⌈a*M⌉₊ ≤ ⌈a*m⌉₊ + ⌈a⌉₊
    rw [show M = m+1 by unfold m; omega]
    apply Nat.ceil_le.mpr
    push_cast
    linarith only [Nat.le_ceil (a*m),Nat.le_ceil a]
  calc
    _ ≤ 2^((⌈a⌉₊+1)+(width θ m+m)) := by
      apply Nat.pow_le_pow_right (by decide)
      have : M = m+1 := by unfold m; omega
      omega
    _ ≤ 2^(⌈a⌉₊+1)*(2*N) := by rw [pow_add]; exact Nat.mul_le_mul_left _ h₀.le
    _ = _ := by rw [← mul_assoc,← pow_succ]

end Bounds.Progression
