import Bounds.LadderPolicyDelay

/-!
# One-step transport of the policy cost law

Test an arbitrary set of total costs. Once the observation block is
before the optimizer, the endpoint and the block duration suffice
to evaluate the test.
-/

noncomputable section
namespace Bounds.Plan
open Real Density Finset Clock Resample Variable Filter
open scoped Classical

variable {R N M d b s t : ℕ} {B : ℝ}

abbrev Accept := ℕ → Prop

def freq (N R l : ℕ) (P : Accept) :=
  mass N (fun x => P (l+score R (2*x+1)))/N

def endAt (R d : ℕ) (P : Accept) (b y : ℕ) := P (b+(d+9*d)+score R y)

def earned (N R d : ℕ) (P : Accept) (s : ℕ) :=
  ∑ t ∈ good (9*d) 1, partMass N d (9*d) s (endAt R d P) t

def ε : ℝ := 1/1000

theorem ep : 0 < ε := by norm_num [ε]

def times (d : ℕ) := good d ε

theorem early (hs : s ∈ times d) : s < 3*d := mem_range.mp (mem_filter.mp hs).1

theorem top (P : Accept) (sz : Size N d) (hr : Delay R d) (hm : Mix 9 B) :
    (∑ s ∈ times d, prob d s * earned N R d P s) ≤
      freq N R 0 P + 2/(d:ℝ)^8+ (↑(30*d:ℕ):ℝ)*(B/(↑(9*d:ℕ):ℝ)^9) := by
  let F (x : ℕ) := P (0+score R (2*x+1))
  let H := endAt R d P
  have hd := sz.hd
  have hn := sz.hn
  have h := Resample.count (N:=N) (r:=d+9*d) (c:=0) (J:=span N) (S:=range (30*d))
    (P:=H) (Q:=fun x => F x ∨ Young R d x) (by omega)
    (fun b _ j hj => by simpa using fit_span hj)
    (fun b hb x hx => by
      by_cases h : Young R d x
      · exact .inr h
      left
      have hh := mem_range.mp hb
      have h₁ : 40*d ≤ clock R (2*x+1) := le_of_not_gt h
      unfold F
      rw [Nat.zero_add,optimal (show b+(d+9*d) ≤ clock R (2*x+1) by omega)]
      exact hx)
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

theorem other (P : Accept) (sz : Size N d) (hr : Delay R d) (hs : s ∈ times d) :
    earned N R d P s ≤ freq (nextN N d s) R (s+d) P + 2/(d:ℝ)^8 := by
  let M := nextN N d s
  let F (x : ℕ) := P (s+d+score R (2*x+1))
  let H := endAt R d P
  have hm : Band d M := .next (Clock.step sz (le_refl ε) hs rfl)
  have hd := sz.hd
  have h₀ := Resample.count (N:=M) (r:=9*d) (c:=d)
    (J:=fun t => span N (s+t)) (S:=good (9*d) 1)
    (P:=fun t => H (s+t)) (Q:=fun x => F x ∨ Young R d x) (by omega)
    (fun _ _ _ hj => fit_next hj)
    (fun t ht x hx => by
      by_cases h : Young R d x
      · exact .inr h
      left
      have hh := mem_range.mp (mem_filter.mp ht).1
      have h₁ : 40*d ≤ clock R (2*x+1) := le_of_not_gt h
      unfold F
      rw [optimal (show t+9*d ≤ clock R (2*x+1) by omega),←Nat.add_assoc,
        show s+d+(t+9*d) = s+t+(d+9*d) by omega]
      exact hx)
  simp only [earned,partMass,←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left h₀ (by unfold weight; positivity))
  let Q := fun x => F x ∨ Young R d x
  change weight N d s * mass M Q ≤ mass M F / M + 2/(d:ℝ)^8
  have hM := hm.pos
  apply le_trans (b:=mass M Q / M)
  · rw [le_div_iff₀ (by positivity),mul_right_comm]
    exact mul_le_of_le_one_left (mass_nonneg ..) (weight_le ..)
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity : (M:ℝ)≠0)]
  apply (mass_or ..).trans
  exact add_le_add le_rfl ((hr M hm).trans_eq (by ring))

theorem complement (hn : 0<N) (R l : ℕ) (P : Accept) :
    freq N R l P + freq N R l (fun n => ¬ P n) = 1 := by
  rw [freq,freq,←add_div,div_eq_iff (by positivity : (N:ℝ)≠0),one_mul,
    mass_eq,mass_eq,←sum_add_distrib]
  trans ∑ _ ∈ range N, (1:ℝ)
  · exact sum_congr rfl fun x _ => by by_cases h : P (l+score R (2*x+1)) <;> simp [h]
  simp

theorem both (P : Accept) (hN : 0 < N) (s t d : ℕ) :
    partMass N d (9*d) s (endAt R d P) t +
    partMass N d (9*d) s (endAt R d (fun n => ¬P n)) t =
    prob (9*d) t * ((2:ℝ)^(s+t) * span N (s+t) / N) := by
  unfold partMass prob
  change weight N d s * stack (fun k => span N (s+k)) (9*d) d
      (fun k => endAt R d P (s+k)) t +
    weight N d s * stack (fun k => span N (s+k)) (9*d) d
      (fun k y => ¬endAt R d P (s+k) y) t = _
  unfold weight
  rw [←mul_add,stack_total _ (fun t => endAt R d P (s+t)),pow_add]
  field_simp

theorem budget (P : Accept) (sz : Size N d)
    (hg : 2*(d:ℝ)^8 ≤ 2^d) (hs : s ∈ times d)
    (ht : Full (9*d) 1 (1/(d:ℝ)^8)) :
    1 - 2/(d:ℝ)^8 ≤ earned N R d P s + earned N R d (fun n => ¬P n) s := by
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

#print axioms budget
end Bounds.Plan
