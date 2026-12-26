import Bounds.LadderPolicyLaw

/-!
# Integrate the tail probabilities on the deterministic support
-/

noncomputable section
namespace Bounds.Plan
open Real Density Finset Clock Resample Variable Filter
open scoped Classical

variable {N R d l H : ℕ}

def avg (N R : ℕ) := (∑ x ∈ range N, (score R (2*x+1):ℝ))/N

theorem layers {v : ℕ} (h : v ≤ H) :
    ∑ j ∈ range H, (if j<v then (1:ℝ) else 0) = v := by
  have hm : (range H).filter (· < v) = range v := by
    ext x
    simp only [mem_filter,mem_range]
    omega
  rw [sum_boole,hm,card_range]

theorem integrate (hn : 0 < N) (h : ∀ x<N, l+score R (2*x+1) ≤ H) :
    ∑ j ∈ range H, freq N R l (fun v => j<v) = l + avg N R := by
  simp only [freq,mass_eq,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]
  have hh : (∑ x ∈ range N, ∑ j ∈ range H,
      if j < l+score R (2*x+1) then (1:ℝ) else 0) =
      ∑ x ∈ range N, ((l:ℝ)+score R (2*x+1)) := by
    apply sum_congr rfl
    intro x hx
    rw [layers (h x (mem_range.mp hx)),Nat.cast_add]
  trans (∑ x ∈ range N, ((l:ℝ)+score R (2*x+1))) * (N:ℝ)⁻¹
  · refine congrArg (· * (N:ℝ)⁻¹) (Eq.trans ?_ hh)
    refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
    by_cases h' : j < l+score R (2*x+1) <;> simp [h']
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←div_eq_mul_inv,avg,
    add_div,mul_comm (N:ℝ),mul_div_cancel_right₀ _ (by positivity : (N:ℝ)≠0)]

def predict (N R d : ℕ) :=
  ∑ s ∈ times d, prob d s*((s:ℝ)+d+avg (nextN N d s) R)

def cap (R d : ℕ) := R*(5000*d)^2+4*d

theorem expected (sz : Size N d) :
    ∑ j ∈ range (cap R d), blend N R d (fun v => j<v) = predict N R d := by
  simp only [blend]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  have hb : Band d (nextN N d s) := .next (Clock.step sz (le_refl ε) hs rfl)
  have hh : ∀ x<nextN N d s, (s+d)+score R (2*x+1) ≤ cap R d := by
    intro x hx
    have hv := hb.score sz.hd hx R
    have := early hs
    unfold cap
    omega
  rw [←mul_sum,integrate hb.pos hh,Nat.cast_add]

theorem recurrence (sz : Size N d) (h : Setup R d) :
    |avg N R-predict N R d| ≤ (cap R d:ℝ)*(1/(d:ℝ)^7) := by
  have ht : ∀ x<N, 0+score R (2*x+1) ≤ cap R d := by
    intro x hx
    have hv := (Band.self sz).score sz.hd hx R
    unfold cap
    omega
  have he := integrate sz.hn ht
  rw [Nat.cast_zero,zero_add] at he
  rw [←he,←expected sz,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [card_range,nsmul_eq_mul] using
    sum_le_card_nsmul (range (cap R d))
      (fun j => |freq N R 0 (fun v => j<v)-blend N R d (fun v => j<v)|)
      (1/(d:ℝ)^7) (fun j _ => h.2.2 N sz _)

theorem precise (R : ℕ) (hr : 1 ≤ R) :
    ∀ᶠ d : ℕ in atTop, ∀ N : ℕ, Size N d →
      |avg N R - predict N R d| ≤ 1/(d:ℝ)^3 := by
  filter_upwards [setup hr,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (R*5000^2+4:ℝ))] with d h hd he N sz
  apply (recurrence sz h).trans
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd' := zero_lt_one.trans_le hp
  unfold cap
  push_cast
  field_simp
  have h₁ : (d:ℝ) ≤ d^2 := by linarith only [mul_le_mul_of_nonneg_right hp hd'.le]
  linarith only [mul_le_mul_of_nonneg_right (he.trans h₁) hd'.le,hp]

#print axioms precise
end Bounds.Plan
