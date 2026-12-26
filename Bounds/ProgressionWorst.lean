import Bounds.ProgressionMany

/-! Unbounded subsequences of slow inputs, conditional only on the
separation scales. The statement with r = 0 uses the actual minimum
number of Step operations. -/

noncomputable section
namespace Bounds.Progression
open Density Real Filter Finset
open scoped Classical

variable {θ C D r d : ℝ} {M : ℕ}

theorem transfer {P : ℕ → Prop} (ht : 0 < θ) (ht' : θ < 1) (hd : 0 < d)
    (h : ∃ᶠ M : ℕ in atTop,
      mass (2^M) (fun y => P (start (width θ M) y)) ≤ (2:ℝ)^M*exp (-d*M)) :
    ∃ᶠ n : ℕ in atTop, 2 ≤ n ∧ ¬ P n := by
  refine frequently_atTop.mpr (fun N => ?_)
  have hp := div_pos ht (sub_pos.mpr ht')
  have htend := tendsto_natCast_atTop_atTop.const_mul_atTop hp
  obtain ⟨M,hM,h₀,h₁⟩ := (h.and_eventually ((eventually_gt_atTop 0).and
    (htend.eventually (eventually_ge_atTop (↑(N+2:ℕ):ℝ))))).exists
  have h₂ : N+2 ≤ width θ M := by
    exact_mod_cast h₁.trans (Nat.le_ceil _)
  have h₃ : ∃ y < 2^M, ¬ P (start (width θ M) y) := by
    by_contra! he
    have hh : mass (2^M) (fun y => P (start (width θ M) y)) = (2:ℝ)^M := by
      rw [mass,filter_eq_self.mpr (fun y hy => he y (mem_range.mp hy)),
        card_range,Nat.cast_pow,Nat.cast_ofNat]
    rw [hh] at hM
    have h₄ : exp (-d*M) < 1 := exp_lt_one_iff.mpr (by
      linarith only [mul_pos hd (Nat.cast_pos (α:=ℝ) |>.mpr h₀)])
    exact hM.not_gt (mul_lt_of_lt_one_right (by positivity) h₄)
  obtain ⟨y,_,hy⟩ := h₃
  have hh : N+2 ≤ start (width θ M) y := by
    have h₄ := Nat.lt_two_pow_self (n:=width θ M)
    have h₅ := Nat.le_mul_of_pos_right (2^(width θ M)) (by omega : 0 < y+1)
    unfold start
    omega
  exact ⟨_,by omega,by omega,hy⟩

theorem approach (hD : 0 < D) (h : C < D+extra) :
    ∃ θ E : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < E ∧ C < E ∧ E < D+θ*extra := by
  have h₁ : (C-D)/extra < 1 := (div_lt_one extra_pos).mpr (by linarith)
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (max_lt zero_lt_one h₁)
  obtain ⟨ht,hq⟩ := max_lt_iff.mp hθ
  have hk := (div_lt_iff₀ extra_pos).mp hq
  obtain ⟨E,he,he'⟩ := exists_between (max_lt (add_pos hD (mul_pos ht extra_pos))
    (show C < D+θ*extra by linarith only [hk]))
  exact ⟨θ,E,ht,hθ',(max_lt_iff.mp he).1,(max_lt_iff.mp he).2,he'⟩

theorem weighted (sep : Scales) (hr : 0 ≤ r) (h : C < Price.speed r+extra) :
    ∃ᶠ n : ℕ in atTop, ∀ a b e : ℕ, Trace n a b 1 e →
      C*log n < (a:ℝ)+b+r*e := by
  obtain ⟨θ,E,ht,ht',he,h₁,h₂⟩ := approach (Price.speed_pos hr) h
  obtain ⟨d,hd,hm⟩ := many sep hr ht ht' he h₂
  apply (transfer (P:=Price.Fast r E) ht ht' hd hm).mono
  intro n hn a b e q
  have hl : 0 < log n := log_pos (by exact_mod_cast hn.1)
  exact (mul_lt_mul_of_pos_right h₁ hl).trans_le (le_of_not_gt
    (fun hh => hn.2 ⟨a,b,e,q,hh⟩))

theorem worst (sep : Scales) (h : C < Density.speed+extra) :
    ∃ᶠ n : ℕ in atTop, C*log n < tau n := by
  obtain ⟨θ,E,ht,ht',he,h₁,h₂⟩ := approach Density.speed_pos h
  obtain ⟨d,hd,hm⟩ := slow sep ht ht' he h₂
  apply (transfer (P:=fun n => (tau n:ℝ) < E*log n) ht ht' hd hm).mono
  intro n hn
  have hl : 0 < log n := log_pos (by exact_mod_cast hn.1)
  exact (mul_lt_mul_of_pos_right h₁ hl).trans_le (le_of_not_gt hn.2)

theorem numerical : 6.777 < Density.speed+extra := by
  have h₁ : 1.442 < 1/log 2 := (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    (by linarith only [log_two_lt_d9])
  have h₂ : 0.910 < 1/log 3 := (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<3))).mpr
    (by linarith only [Drift.log_three_upper])
  unfold extra
  linarith only [h₁,h₂,SpeedCanonical.lower_speed]

theorem worst_explicit (sep : Scales) :
    ∃ᶠ n : ℕ in atTop, 6.777*log n < tau n :=
  worst sep numerical

end Bounds.Progression
