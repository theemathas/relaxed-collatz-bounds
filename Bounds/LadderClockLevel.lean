import Bounds.LadderClockUniform
import Bounds.LadderClockStay
import Bounds.LadderCapPath

/-!
# Clock envelope to a small target

For all times up to a visit to x' ≤ 2^z the running cost is at most
the initial benchmark plus a constant times √(z log x).
-/

noncomputable section
namespace Bounds.Clock
open Real Density Variable Finset
open scoped Classical

variable {x z N T : ℕ} {M U d K : ℝ}

def On (z x : ℕ) : Prop :=
  ∃ t : ℕ, Prefix.ordinary^[t] x ≤ 2^z ∧
    ∀ k ≤ t, (k:ℝ)+rate*log (Prefix.ordinary^[k] x) ≤
      rate*log x+10^14*√(z*log x)

theorem ready (h : x ≤ 2^z) : On z x := by
  refine ⟨0,h,fun k hk => ?_⟩
  simp only [Nat.eq_zero_of_le_zero hk,Function.iterate_zero_apply,Nat.cast_zero,zero_add]
  exact le_add_of_nonneg_right (by positivity)

theorem above (h : ¬ On z x) : 0 < x ∧ (z:ℝ) < 2*log x := by
  have hh := lt_of_not_ge (fun h' => h (ready h'))
  have hx : 0 < x := lt_trans (by positivity) hh
  have h₁ := log_lt_log (by positivity) (Nat.cast_lt (α:=ℝ) |>.mpr hh)
  push_cast at h₁
  rw [log_pow] at h₁
  exact ⟨hx,by linarith only [h₁,mul_le_mul_of_nonneg_left log2_bounds.1 (Nat.cast_nonneg z)]⟩

theorem even (p : On z x) : On z (2*x) := by
  by_cases h : x=0
  · simpa [h] using p
  obtain ⟨t,ht,hk⟩ := p
  have h' : Prefix.ordinary (2*x)=x := by simp [Prefix.ordinary]
  have hl : log (2*x:ℕ) = log 2+log x := by
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by positivity)]
  have h₂ : 1 ≤ rate*log 2 := by
    have h₁ := log_le_log (by norm_num : (0:ℝ)<4/3) (by norm_num : (4:ℝ)/3 ≤ 2)
    have ht := mul_le_mul_of_nonneg_left h₁ rate_pos.le
    have h₀ : rate * log (4/3) = 3 :=
      div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<4/3)).ne'
    linarith only [ht,h₀]
  have he := sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (show log x ≤ log (2*x:ℕ) by linarith only [hl,log2_bounds.1])
    (Nat.cast_nonneg (α:=ℝ) z))
  refine ⟨t+1,by rwa [Function.iterate_succ_apply,h'],?_⟩
  rintro (_|k) hq
  · simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_add]
    exact le_add_of_nonneg_right (by positivity)
  rw [Function.iterate_succ_apply,h',Nat.cast_succ]
  linarith only [congrArg (rate*·) hl,h₂,he,hk k (by omega)]

theorem odd_on (hz : 1 ≤ (z:ℝ)) (hv : Cap.Bulk (log N) z (2*x+1))
    (p : Ride.Pass N z z x) : On z (2*x+1) := by
  by_contra h
  obtain ⟨_,h₁⟩ := above h
  obtain ⟨t,_,ht,hk⟩ := p
  apply h
  refine ⟨t,ht,?_⟩
  have hl := log_nat_nonneg (2*x+1)
  have h₂ : (z:ℝ) ≤ 2*√(z*log (2*x+1:ℕ)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg z),sq_nonneg (z:ℝ)]
  have h₃ : √(z*log N) ≤ 2*√(z*log (2*x+1:ℕ)) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show log N ≤ 4*log (2*x+1:ℕ)
      by linarith only [hv.2,h₁,hl]) (Nat.cast_nonneg z)]
  intro k hk'
  have h₄ := hk k hk'
  rcases (log_nat_nonneg N).eq_or_lt with h₅|h₅
  · rw [←h₅,mul_zero,Nat.cast_zero,zero_add] at h₄
    exact h₄.trans (add_nonneg (mul_nonneg rate_pos.le hl) (by positivity))
  rw [paid h₅,Nat.cast_zero,zero_add] at h₄
  linarith only [h₄,mul_le_mul_of_nonneg_left hv.2 rate_pos.le,
    mul_le_mul_of_nonneg_right rate_le (Nat.cast_nonneg z),h₂,h₃,hz]

theorem odd_mass (hz : 1 ≤ (z:ℝ)) (N : ℕ) :
    mass N (fun x => ¬On z (2*x+1)) ≤ N*(Ride.bad N z z+2*exp (-z)) := by
  rcases Nat.eq_zero_or_pos N with hn|hn
  · simp [hn,mass]
  let Q := fun x => ¬Cap.Bulk (log N) z (2*x+1)
  have h₀ := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have h₁ : mass N Q ≤ 2*N*exp (-z) := by
    have hm : N*exp (-(z:ℝ)) = exp (log N-z) := by
      rw [sub_eq_add_neg,exp_add,exp_log h₀]
    by_cases h : ∃ x, Q x
    · obtain ⟨x,h⟩ := h
      have hh (y : ℕ) (hy : Q y) : (2*y+1:ℕ) ≤ N*exp (-(z:ℝ)) := by
        rw [hm,←log_le_iff_le_exp (by positivity)]
        have := lt_of_not_ge (fun he => hy ⟨by omega,he⟩)
        linarith only [this]
      have hw : mass N Q ≤ N*exp (-(z:ℝ))+1 :=
        mass_width (by positivity) fun i j _ hj => by
          have hh' := hh j hj
          push_cast at hh'
          linarith only [hh',Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
      have hx := hh x h
      push_cast at hx
      linarith only [hw,hx,Nat.cast_nonneg (α:=ℝ) x]
    rw [mass_zero (fun x _ hx => h ⟨x,hx⟩)]
    positivity
  refine le_trans (mass_mono le_rfl ?_) ((mass_or N (fun x => ¬Ride.Pass N z z x) Q).trans
    ((add_le_add le_rfl h₁).trans (le_of_eq ?_)))
  · intro x _ h
    by_cases p : Ride.Pass N z z x
    · exact .inr (fun h' => h (odd_on hz h' p))
    exact .inl p
  rw [Ride.bad,mul_add,mul_div_cancel₀ _ h₀.ne']
  ring

end Bounds.Clock
