import Bounds.LadderPolicyLaw
import Bounds.LadderPolicyBound

/-!
# Transferring events that become invariant far above a threshold

The event may change close to the target or if the score is minimized
unexpectedly early. We exclude both possibilities inside a short
initial block.
-/

noncomputable section
namespace Bounds.Gate
open Real Density Finset Clock Resample Variable Filter Plan
open scoped Classical

variable {d N s : ℕ} {P : Plan.Accept} {B : ℝ}

def Skip (d x : ℕ) := x < 2^(150*d) ∨ Young 1 d x

def Light (d : ℕ) : Prop :=
  ∀ N, Band d N → mass N (Skip d) ≤ N*(3/(d:ℝ)^8)

theorem light : ∀ᶠ d : ℕ in atTop, Light d := by
  filter_upwards [Plan.delay (show 1≤1 by decide),Resample.large 8,
    eventually_ge_atTop 1] with d hr hg hd N p
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h₁ : ((2:ℝ)^(150*d)) ≤ N*(1/(d:ℝ)^8) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    have h₂ : (2:ℝ)^(150*d)*2^d ≤ N := by exact_mod_cast p.large
    exact le_trans (mul_le_mul_of_nonneg_left
      (by linarith only [hg,show (0:ℝ) ≤ d^8 by positivity]) (by positivity)) h₂
  apply le_trans (mass_or N (fun x => x<2^(150*d)) (Young 1 d))
  apply (add_le_add (mass_small N _) (hr N p)).trans
  push_cast
  rw [show (2:ℝ)/d^8 = 2*(1/d^8) by ring,show (3:ℝ)/d^8 = 3*(1/d^8) by ring]
  linarith only [h₁]

def Stable (d : ℕ) (P : Plan.Accept) : Prop :=
  ∀ x, ¬Skip d x → ∀ k ≤ 40*d, P (Prefix.ordinary^[k] (2*x+1)) ↔ P (2*x+1)

theorem Stable.neg (h : Stable d P) : Stable d (fun x => ¬P x) :=
  fun x hx k hk => not_congr (h x hx k hk)

def freq (P : Plan.Accept) (N : ℕ) := mass N (fun x => P (2*x+1))/N

theorem complement (hn : 0<N) (P : Plan.Accept) :
    freq P N + freq (fun n => ¬P n) N = 1 := by
  rw [freq,freq,←add_div,div_eq_iff (by positivity : (N:ℝ)≠0),one_mul,
    mass_eq,mass_eq,←sum_add_distrib]
  trans ∑ _ ∈ range N, (1:ℝ)
  · exact sum_congr rfl fun x _ => by by_cases h : P (2*x+1) <;> simp [h]
  simp

def earned (N d : ℕ) (P : Plan.Accept) (s : ℕ) :=
  ∑ t ∈ good (9*d) 1, partMass N d (9*d) s (fun _ => P) t

theorem nonneg (P : Plan.Accept) (N : ℕ) : 0 ≤ freq P N :=
  div_nonneg (mass_nonneg ..) (Nat.cast_nonneg _)

theorem top (hp : Stable d P) (sz : Size N d) (hr : Light d) (hm : Mix 9 B) :
    (∑ s ∈ times d, prob d s * earned N d P s) ≤
      freq P N + 3/(d:ℝ)^8+ (↑(30*d:ℕ):ℝ)*(B/(↑(9*d:ℕ):ℝ)^9) := by
  let F (x : ℕ) := P (2*x+1)
  let H := fun _ : ℕ => P
  have hd := sz.hd
  have hn := sz.hn
  have h := Resample.count (N:=N) (r:=d+9*d) (c:=0) (J:=span N) (S:=range (30*d))
    (P:=H) (Q:=fun x => F x ∨ Skip d x) (by omega)
    (fun b _ j hj => by simpa using fit_span hj)
    (fun b hb x hx => by
      by_cases h : Skip d x
      · exact .inr h
      left
      have hh := mem_range.mp hb
      exact (hp x h (b+(d+9*d)) (by omega)).mp hx)
  have hs : times d ⊆ range (30*d) := fun _ h => mem_range.mpr ((early h).trans_le (by omega))
  have ht : ∀ s ∈ times d, ∀ t ∈ good (9*d) 1, s+t < 30*d := by
    intro s hs t ht
    have := early hs
    have := mem_range.mp (mem_filter.mp ht).1
    omega
  simp only [earned,mul_sum]
  apply le_trans (triangle (f:=fun s t => prob d s * partMass N d (9*d) s H t)
    (fun i j => mul_nonneg (prob_nn ..) (partMass_nn ..)) hs ht)
  apply le_trans (sum_le_sum fun b _ => per_clock hm hn hd le_rfl b H)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add_left
  have h₀ := Nat.cast_pos (α:=ℝ) |>.mpr hn
  simp only [div_eq_mul_inv,←sum_mul]
  rw [←div_eq_mul_inv,div_le_iff₀ h₀,freq,add_mul,div_mul_cancel₀ _ h₀.ne']
  apply (h.trans (mass_or ..)).trans
  exact add_le_add le_rfl ((hr N (.self sz)).trans_eq (by ring))

theorem other (hp : Stable d P) (sz : Size N d) (hr : Light d) (hs : s ∈ times d) :
    earned N d P s ≤ freq P (nextN N d s) + 3/(d:ℝ)^8 := by
  let M := nextN N d s
  let F (x : ℕ) := P (2*x+1)
  let H := fun _ : ℕ => P
  have hm : Band d M := .next (Clock.step sz (le_refl ε) hs rfl)
  have hd := sz.hd
  have h₀ := Resample.count (N:=M) (r:=9*d) (c:=d)
    (J:=fun t => span N (s+t)) (S:=good (9*d) 1)
    (P:=fun t => H (s+t)) (Q:=fun x => F x ∨ Skip d x) (by omega)
    (fun _ _ _ hj => fit_next hj)
    (fun t ht x hx => by
      by_cases h : Skip d x
      · exact .inr h
      left
      have hh := mem_range.mp (mem_filter.mp ht).1
      exact (hp x h (t+9*d) (by omega)).mp hx)
  simp only [earned,partMass,←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left h₀ (by unfold weight; positivity))
  let Q := fun x => F x ∨ Skip d x
  change weight N d s * mass M Q ≤ mass M F / M + 3/(d:ℝ)^8
  have hM := hm.pos
  apply le_trans (b:=mass M Q / M)
  · rw [le_div_iff₀ (by positivity),mul_right_comm]
    exact mul_le_of_le_one_left (mass_nonneg ..) (weight_le ..)
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity : (M:ℝ)≠0)]
  apply (mass_or ..).trans
  exact add_le_add le_rfl ((hr M hm).trans_eq (by ring))

theorem both (P : Plan.Accept) (hN : 0 < N) (s t d : ℕ) :
    partMass N d (9*d) s ((fun _ : ℕ => P)) t +
    partMass N d (9*d) s ((fun _ : ℕ => fun n => ¬P n)) t =
    prob (9*d) t * ((2:ℝ)^(s+t) * span N (s+t) / N) := by
  unfold partMass prob
  change weight N d s * stack (fun k => span N (s+k)) (9*d) d
      (fun k => (fun _ : ℕ => P) (s+k)) t +
    weight N d s * stack (fun k => span N (s+k)) (9*d) d
      (fun k y => ¬(fun _ : ℕ => P) (s+k) y) t = _
  unfold weight
  rw [←mul_add,stack_total _ (fun t => (fun _ : ℕ => P) (s+t)),pow_add]
  field_simp

theorem budget (P : Plan.Accept) (sz : Size N d)
    (hg : 2*(d:ℝ)^8 ≤ 2^d) (hs : s ∈ times d)
    (ht : Full (9*d) 1 (1/(d:ℝ)^8)) :
    1 - 2/(d:ℝ)^8 ≤ earned N d P s + earned N d (fun n => ¬P n) s := by
  have hc := clock_upper (9*d) 1
  unfold earned
  rw [←sum_add_distrib]
  have hm : ∀ t ∈ good (9*d) 1, s+t < 30*d := by
    intro t ht
    have := early hs
    have := mem_range.mp (mem_filter.mp ht).1
    omega
  let T := good (9*d) 1
  apply le_trans (b:=(∑ t ∈ T, prob (9*d) t) * (1-1/(d:ℝ)^8))
  · rw [show 2/(d:ℝ)^8 = 2*(1/(d:ℝ)^8) by ring]
    change (∑ t ∈ T, prob (9*d) t) ≤ 1 at hc
    change 1-1/(d:ℝ)^8 ≤ ∑ t ∈ T, prob (9*d) t at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(d:ℝ)^8)]
  rw [sum_mul]
  refine sum_le_sum fun t h => ?_
  rw [both P sz.hn]
  exact mul_le_mul_of_nonneg_left (span_good sz.bits sz.hd hg (hm t h)) (prob_nn ..)

end Bounds.Gate
