import Bounds.BasinMeanMGF

/-!
# Stretched exponential tails of the optimal up count

There is a single power saving in the width of the window for
all horizons and for every conditioning on the past. The exceptional
probability has a fixed fourth-root exponential bound.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter Finset
open scoped Classical

variable {C u δ : ℝ} {n m i d : ℕ}

private theorem conditional (hc : 1 ≤ C) (hd : Domination C)
    (hm : 0 < m) (hu : 0<u) (hu' : u ≤ 1) (hs : Control C m (u*m))
    (hp : d < 2^i) {t : ℝ} (ht : 0<t) (hq : t*m=u) (n : ℕ) :
    avg n (fun x => exp (t*inc i n d x) + exp (-t*inc i n d x)) ≤
      (1+C)*exp ((10*C+1)*t*u*n+u) := by
  have h₁ := mgf hc hd hm hu hu' hs (s:=t) (by rw [abs_of_pos ht,hq]) n
  have h₂ := mgf hc hd hm hu hu' hs (s:=-t) (by rw [abs_neg,abs_of_pos ht,hq]) n
  rw [abs_of_pos ht] at h₁
  rw [abs_neg,abs_of_pos ht] at h₂
  rw [avg_plus,add_mul,one_mul]
  apply add_le_add
  · apply le_trans _ h₁
    apply increasing (f:=fun z => exp (t*((z:ℝ)-μ*n)))
    intro x y he
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Nat.cast_le.mpr he) _) ht.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hc))
  refine decreasing hc hd hp n (f:=fun z => exp (-t*((z:ℝ)-μ*n))) ?_ (exp_pos _).le
  intro x y he
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (sub_le_sub_right (Nat.cast_le.mpr he) _) (neg_nonpos.mpr ht.le))

private theorem fourth (hm : 1 ≤ m) (hn : m^4 ≤ n)
    (hu : 0<u) (hs : 1 ≤ u*m) {t : ℝ} (ht : 0<t) (he : t*m=u) :
    (n:ℝ)^(1/4:ℝ) ≤ t*u*n := by
  have hmn : (m:ℝ)^4 ≤ n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hi : (1:ℝ) ≤ t*u*(m:ℝ)^3 := by
    rw [show t*u*(m:ℝ)^3 = (u*m)^2 by rw [←he];ring]
    exact one_le_pow₀ hs
  have hh : (1:ℝ) ≤ (t*u)^4*n^3 := by
    have h := one_le_pow₀ (n:=4) hi
    rw [mul_pow,←pow_mul,show (3:ℕ)*4 = 4*3 from rfl,pow_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmn _) (by positivity))
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [←rpow_mul_natCast (by positivity)]
  norm_num
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n)]

theorem window_of_mgf (hc : 1 ≤ C)
    (hm : 1 ≤ m) (hn : m^4 ≤ n) (hu : 0<u) (hs' : 1 ≤ u*m)
    (f : ℕ → ℝ) (hh : ∀ t : ℝ, 0<t → t*m=u →
      avg n (fun x => exp (t*f x) + exp (-t*f x)) ≤
        (1+C)*exp ((10*C+1)*t*u*n+u))
    {R : ℝ} (hR : (10*C+3)*u*n ≤ R) :
    mass (2^n) (fun x => R ≤ |f x|) ≤
      2^n*((1+C)*exp (-(n:ℝ)^(1/4:ℝ))) := by
  let t := u/m
  have ht : 0<t := by unfold t;positivity
  have he : t*m=u := div_mul_cancel₀ _ (by positivity)
  have h₁ := hh t ht he
  have h₂ := fourth hm hn hu hs' ht he
  have h₃ := mul_le_mul_of_nonneg_left (leftover hm hn hu.le hs') ht.le
  rw [he] at h₃
  have h₄ : (10*C+1)*t*u*n+u ≤ -(n:ℝ)^(1/4:ℝ) + t*R := by
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hR ht.le]
  apply le_of_mul_le_mul_right _ (exp_pos (t*R))
  apply le_trans (mass_tilt (N:=2^n)
    (fun x => exp (t*f x) + exp (-t*f x)) (fun x => by positivity) ?_)
  · rw [avg,div_le_iff₀ (by positivity)] at h₁
    apply h₁.trans
    have hh := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₄)
      (by linarith only [hc] : (0:ℝ)≤1+C)
    rw [exp_add _ (t*R)] at hh
    linarith only [mul_le_mul_of_nonneg_right hh (show (0:ℝ)≤2^n by positivity)]
  intro x _ hx
  have hx' : R ≤ f x ∨ R ≤ -f x := le_abs.mp hx
  rcases hx' with h|h
  · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.le)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
  rw [neg_mul,←mul_neg]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.le)

/-- Uniform even after an arbitrary fixed sequence of low bits. -/
theorem deviation (hc : 1 ≤ C) (hd : Domination C) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ i d : ℕ, d < 2^i →
    mass (2^n) (fun x => K*(n:ℝ)^(1-δ) ≤ |inc i n d x|) ≤
      2^n*((1+C)*exp (-(n:ℝ)^(1/4:ℝ))) := by
  obtain ⟨δ,hδ,h⟩ := scale hc hd
  have hC : 0<C := zero_lt_one.trans_le hc
  refine ⟨δ,(10*C+3)*2,hδ,by positivity,?_⟩
  intro n hn i d hp
  obtain ⟨m,u,hm,hl,hu,hu',h₀,h₁,hs⟩ := h n hn
  apply window_of_mgf hc hm hl hu h₀ (inc i n d)
    (fun _ ht he => conditional hc hd hm hu hu' hs hp ht he n)
  have h₂ : (0:ℝ)<n := by exact_mod_cast hn
  rw [rpow_sub h₂,rpow_one,←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ (10*C+3)*n)]

#print axioms deviation
end Bounds.BasinMean
