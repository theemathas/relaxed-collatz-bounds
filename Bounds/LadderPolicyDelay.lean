import Bounds.LadderPolicy

/-! No optimization entirely within the observation window is competitive
unless the initial value is tiny or a later small-target visit fails. -/

noncomputable section
namespace Bounds.Plan
open Real Density Finset Clock Resample Variable Filter
open scoped Classical

variable {R x k n y d N : ℕ}

theorem bound_of_hit (hr : 1 ≤ R) (hd : 10 ≤ d)
    (p : Band d N) (h : hit (benchmark+1) N (50*d) x) :
    score R (2*x+1) ≤ R*(100*d)^2 := by
  obtain ⟨t,_,ht,hy⟩ := h
  let y := Prefix.ordinary^[t] (2*x+1)
  have ht' : t ≤ 62000*d := by
    change (t:ℝ) ≤ (rate+1)*log N at ht
    exact_mod_cast (show (t:ℝ) ≤ 62000*d by
      linarith only [ht,p.hi,mul_le_mul_of_nonneg_right rate_le (log_nat_nonneg N)])
  have hm : Nat.log 2 y ≤ 50*d := by
    exact (Nat.log_mono_right (b:=2) hy).trans (Nat.log_pow (by decide) _).le
  apply (score_le R t _).trans
  calc
    _ ≤ 62000*d + R*(50*d)^2 := Nat.add_le_add ht' (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hm _))
    _ ≤ _ := by
      have hh : 62000*d ≤ 7500*d^2 := by
        linarith only [Nat.mul_le_mul_right d hd,Nat.zero_le d]
      linarith only [hh,Nat.mul_le_mul_right (7500*d^2) hr]

def Young (R d x : ℕ) := clock R (2*x+1) < 40*d

def Delay (R d : ℕ) : Prop :=
  ∀ N, Band d N → mass N (Young R d) ≤ N*(2/(d:ℝ)^8)

theorem delay (hr : 1 ≤ R) : ∀ᶠ d : ℕ in atTop, Delay R d := by
  obtain ⟨c,K,hc,hK,h⟩ := Resample.power (C:=benchmark+1) (by linarith)
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Density.poly_exp 8 hK (show 0<50*c by positivity))
  filter_upwards [he,Resample.large 8,eventually_ge_atTop 10] with d hp hg hd
  intro N p
  have hn := p.pos
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
  have h₁ : ((2:ℝ)^(150*d)) ≤ N*(1/(d:ℝ)^8) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    have h₂ : (2:ℝ)^(150*d)*2^d ≤ N := by exact_mod_cast p.large
    exact le_trans (mul_le_mul_of_nonneg_left
      (by linarith only [hg,show (0:ℝ) ≤ d^8 by positivity]) (by positivity)) h₂
  have h₂ : mass N (fun x => ¬hit (benchmark+1) N (50*d) x) ≤ N*(1/(d:ℝ)^8) := by
    have hm := h (50*d) N
    unfold fail at hm
    have h₃ : K*exp (-c*(↑(50*d:ℕ):ℝ)) ≤ 1/(d:ℝ)^8 := by
      push_cast
      rw [neg_mul,exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),
        one_mul,show c*(50*d:ℝ) = 50*c*d by ring]
      exact hp
    rw [mul_comm (N:ℝ)]
    exact (div_le_iff₀ (by positivity)).mp (hm.trans h₃)
  refine le_trans (mass_mono le_rfl ?_) ((mass_or ..).trans
    ((add_le_add (mass_small N (2^(150*d))) h₂).trans ?_))
  · intro x hx hy
    rcases lt_or_ge x (2^(150*d)) with hh|hh
    · exact .inl hh
    exact .inr fun hh' => (late (d:=d) hr (by omega) (by omega) (bound_of_hit hr hd p hh')).not_gt hy
  push_cast
  rw [show (2:ℝ)/d^8 = 2*(1/d^8) by ring]
  linarith only [h₁]

#print axioms delay
end Bounds.Plan
