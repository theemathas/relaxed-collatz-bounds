import Bounds.LadderTrack

/-!
# A terminal comparison on the starting band
-/

noncomputable section
namespace Bounds.Track
open Real Density Finset Variable Resample Plan Filter
open scoped Classical

variable {x z u N : ℕ} {C : ℝ}

theorem pay (x : ℕ) : rate*log x ≤ (Nat.log 2 x:ℝ)^2+1000 := by
  rcases Nat.eq_zero_or_pos x with hx|hx
  · simp [hx]
  have hp : (x:ℝ) ≤ 2^(Nat.log 2 x+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) x).le
  have h := log_le_log (Nat.cast_pos.mpr hx) hp
  rw [log_pow,Nat.cast_add,Nat.cast_one] at h
  have hl : log x ≤ (Nat.log 2 x:ℝ)+1 := h.trans
    (mul_le_of_le_one_right (by positivity) Clock.log2_bounds.2)
  linarith only [sq_nonneg ((Nat.log 2 x:ℝ)-15),
    mul_le_mul_of_nonneg_right rate_le (log_nat_nonneg x),hl]

theorem score_near (h : Clock.Accurate C u x) :
    |(score 1 x:ℝ)-rate*log x| ≤ C*√(u*log x)+(u:ℝ)^2+1000 := by
  obtain ⟨t,ht,hh⟩ := h
  let y := Prefix.ordinary^[t] x
  have hy : Nat.log 2 y ≤ u :=
    (Nat.log_mono_right (b:=2) ht).trans (Nat.log_pow (by decide) _).le
  have hs : score 1 x ≤ t+u^2 := (score_le 1 t x).trans
    (Nat.add_le_add_left (by simpa only [one_mul] using Nat.pow_le_pow_left hy 2) t)
  have hs' : (score 1 x:ℝ) ≤ t+(u:ℝ)^2 := by exact_mod_cast hs
  have hc : (clock 1 x:ℝ)+(Nat.log 2 (halt 1 x):ℝ)^2 = score 1 x := by
    exact_mod_cast (by simpa using value 1 x :
      clock 1 x+(Nat.log 2 (halt 1 x))^2 = score 1 x)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hh t le_rfl)
  apply abs_le.mpr
  constructor
  · rcases le_total (clock 1 x) t with ht'|ht'
    · have ha := (abs_le.mp (hh _ ht')).1
      unfold halt at hc
      linarith only [ha,hc,pay (Prefix.ordinary^[clock 1 x] x),sq_nonneg (u:ℝ)]
    have hy' : (Nat.log 2 y:ℝ) ≤ u := by exact_mod_cast hy
    linarith only [h₁,pay y, pow_le_pow_left₀ (Nat.cast_nonneg _) hy' 2,hc,
      sq_nonneg (Nat.log 2 (halt 1 x):ℝ),Nat.cast_le (α:=ℝ) |>.mpr ht']
  linarith only [hs',h₂,mul_nonneg rate_pos.le (log_nat_nonneg (Prefix.ordinary^[t] x))]

def factor (C : ℝ) (u : ℕ) :=
  (2*C+rate)*(50*√u)+(u:ℝ)^2+1000

theorem factor_pos (hc : 0<C) (u : ℕ) : 0<factor C u := by
  have hr := rate_pos
  unfold factor
  positivity

theorem near (hz : 1≤z) (hu : 1≤u) (hc : 0<C) (hx : 2^z≤x)
    (hl : log x ≤ 2500*z) (h : Clock.Accurate C u x) : Near u z (factor C u) x := by
  intro y hy hy'
  have hxp : 0<x := lt_of_lt_of_le (by positivity) hx
  have hyp : 0<y := lt_of_lt_of_le (by positivity) hy
  have h₂ : (2:ℝ)^z ≤ x := by exact_mod_cast hx
  obtain ⟨t,ht,hm,hh⟩ := Limits.passage_of_accurate hu h y hy (hy'.trans h₂)
  refine ⟨_,⟨ht,hm⟩,?_⟩
  rw [log_div (Nat.cast_pos.mpr hxp).ne' hyp.ne'] at hh
  have h₁ := score_near h
  have h₃ : √(u*log x) ≤ 50*√u*√z := by
    have h₄ : (50:ℝ) = √2500 := by
      symm
      rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [h₄,←sqrt_mul (by norm_num),←sqrt_mul (by positivity)]
    exact sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg u)])
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0≤2*C+rate by have := rate_pos;positivity)
  have h₅ := mul_le_mul_of_nonneg_left
    (one_le_sqrt.mpr (by exact_mod_cast hz : (1:ℝ)≤z))
    (show 0 ≤ (u:ℝ)^2+1000 by positivity)
  unfold factor
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2,h₄,h₅]

theorem base (hz : 1≤z) (hu : 1≤u) (hc : 0<C) (hl : log N ≤ 2500*z) :
    mass N (fun x => ¬Near u z (factor C u) x) ≤
      mass N (fun x => ¬Clock.Accurate C u x)+(2:ℝ)^z := by
  apply le_trans (mass_mono (Q:=fun x => ¬ Clock.Accurate C u x ∨ x<2^z) le_rfl ?_)
  · exact (mass_or ..).trans (add_le_add le_rfl (by exact_mod_cast mass_small N (2^z)))
  intro x hx h
  by_cases ht : x<2^z
  · exact .inr ht
  have hxp : 0<x := lt_of_lt_of_le (by positivity : 0<2^z) (le_of_not_gt ht)
  exact .inl fun he => h (near hz hu hc (le_of_not_gt ht)
    ((log_le_log (Nat.cast_pos.mpr hxp) (Nat.cast_le.mpr hx.le)).trans hl) he)

theorem large (hz : 1≤z) (h : 10*z ≤ log N) :
    0<N ∧ (2:ℝ)^z ≤ N*(1/z) := by
  have hp : (1:ℝ)≤z := by exact_mod_cast hz
  have hn : 0<N := by
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀,Nat.cast_zero,log_zero] at h
    linarith only [h,hp]
  refine ⟨hn,?_⟩
  have h₂ : (2:ℝ)^z*2^z ≤ N := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul
      (by positivity) (by positivity),log_pow]
    linarith only [h,hp,mul_le_mul_of_nonneg_left Clock.log2_bounds.2 (Nat.cast_nonneg z)]
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast z.lt_two_pow_self.le : (z:ℝ)≤2^z) (by positivity)) h₂

#print axioms near
end Bounds.Track
