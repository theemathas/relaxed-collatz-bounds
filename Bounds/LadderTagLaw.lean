import Bounds.LadderPolicyLaw
import Bounds.BasinDensity

/-!
# One-step transport of the policy cost law

Test total cost jointly with any invariant label. Once the observation block is
before the optimizer, the endpoint and the block duration suffice
to evaluate the test.
-/

noncomputable section
namespace Bounds.Tag
open Real Density Finset Clock Resample Variable Filter Plan
open scoped Classical

variable {R N M d b s t : ℕ} {B : ℝ}

abbrev Test := ℕ → ℕ → Prop

def Stable (P : Test) := ∀ k, Basin.Stable (fun x => P x k)

theorem Stable.neg {P : Test} (hp : Stable P) : Stable (fun x k => ¬P x k) :=
  fun k => Basin.Stable.compl (hp k)

def freq (N R l : ℕ) (P : Test) :=
  mass N (fun x => P (2*x+1) (l+score R (2*x+1)))/N

def endAt (R d : ℕ) (P : Test) (b y : ℕ) := P y (b+(d+9*d)+score R y)

def earned (N R d : ℕ) (P : Test) (s : ℕ) :=
  ∑ t ∈ good (9*d) 1, partMass N d (9*d) s (endAt R d P) t

theorem top {P : Test} (hp : Stable P) (sz : Size N d) (hr : Delay R d) (hm : Mix 9 B) :
    (∑ s ∈ times d, prob d s * earned N R d P s) ≤
      freq N R 0 P + 2/(d:ℝ)^8+ (↑(30*d:ℕ):ℝ)*(B/(↑(9*d:ℕ):ℝ)^9) := by
  let F (x : ℕ) := P (2*x+1) (0+score R (2*x+1))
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
      exact ((hp _).iter (b+(d+9*d)) (2*x+1)).mp hx)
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

theorem other {P : Test} (hp : Stable P) (sz : Size N d) (hr : Delay R d) (hs : s ∈ times d) :
    earned N R d P s ≤ freq (nextN N d s) R (s+d) P + 2/(d:ℝ)^8 := by
  let M := nextN N d s
  let F (x : ℕ) := P (2*x+1) (s+d+score R (2*x+1))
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
      exact ((hp _).iter (t+9*d) (2*x+1)).mp hx)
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

theorem complement (hn : 0<N) (R l : ℕ) (P : Test) :
    freq N R l P + freq N R l (fun x n => ¬ P x n) = 1 := by
  rw [freq,freq,←add_div,div_eq_iff (by positivity : (N:ℝ)≠0),one_mul,
    mass_eq,mass_eq,←sum_add_distrib]
  trans ∑ _ ∈ range N, (1:ℝ)
  · exact sum_congr rfl fun x _ => by by_cases h : P (2*x+1) (l+score R (2*x+1)) <;> simp [h]
  simp

theorem both (P : Test) (hN : 0 < N) (s t d : ℕ) :
    partMass N d (9*d) s (endAt R d P) t +
    partMass N d (9*d) s (endAt R d (fun x n => ¬P x n)) t =
    prob (9*d) t * ((2:ℝ)^(s+t) * span N (s+t) / N) := by
  unfold partMass prob
  change weight N d s * stack (fun k => span N (s+k)) (9*d) d
      (fun k => endAt R d P (s+k)) t +
    weight N d s * stack (fun k => span N (s+k)) (9*d) d
      (fun k y => ¬endAt R d P (s+k) y) t = _
  unfold weight
  rw [←mul_add,stack_total _ (fun t => endAt R d P (s+t)),pow_add]
  field_simp

theorem budget (P : Test) (sz : Size N d)
    (hg : 2*(d:ℝ)^8 ≤ 2^d) (hs : s ∈ times d)
    (ht : Full (9*d) 1 (1/(d:ℝ)^8)) :
    1 - 2/(d:ℝ)^8 ≤ earned N R d P s + earned N R d (fun x n => ¬P x n) s := by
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

def blend (N R d : ℕ) (P : Test) :=
  ∑ s ∈ times d, prob d s*freq (nextN N d s) R (s+d) P

theorem total_le (d : ℕ) : (∑ s ∈ times d, prob d s) ≤ 1 := clock_upper d ε

def Setup (R d : ℕ) : Prop :=
  1 ≤ d ∧ Full d ε (1/(d:ℝ)^8) ∧
    ∀ N, Size N d → ∀ P : Test, Stable P → |freq N R 0 P - blend N R d P| ≤ 1/(d:ℝ)^7

theorem limit {P : Test} (hst : Stable P) (sz : Size N d) (hr : Delay R d)
    (hg : 2*(d:ℝ)^8 ≤ 2^d) (ht : Full (9*d) 1 (1/(d:ℝ)^8))
    (hm : Mix 9 B) (hb : 0<B) :
    blend N R d P ≤ freq N R 0 P + (6+30*B)/(d:ℝ)^8 := by
  have h₁ : blend N R d P ≤ (∑ s ∈ times d, prob d s*(earned N R d P s + 4/(d:ℝ)^8)) := by
    refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (prob_nn ..)
    have hn := (Clock.step sz (le_refl ε) hs rfl).hm
    linarith only [budget (R:=R) P sz hg hs ht,other hst.neg sz hr hs,
      complement hn R (s+d) P,show (2:ℝ)/d^8+2/d^8=4/d^8 by ring]
  simp only [mul_add,sum_add_distrib,←sum_mul] at h₁
  apply h₁.trans
  have h₂ := mul_le_mul_of_nonneg_right (total_le d) (by positivity : 0 ≤ (4:ℝ)/d^8)
  apply le_trans (add_le_add (top hst sz hr hm) h₂)
  have hd : 0 < (d:ℝ) := by exact_mod_cast sz.hd
  push_cast
  rw [show 30*(d:ℝ)*(B/(9*d:ℝ)^9) = (30*B/9^9)/(d:ℝ)^8 by field_simp]
  rw [one_mul]
  simp only [add_assoc,←add_div]
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hb]) (by positivity)) _

theorem setup (hr : 1 ≤ R) : ∀ᶠ d : ℕ in atTop, Setup R d := by
  obtain ⟨B,hB,hm⟩ := Tao.joint 9
  filter_upwards [eventually_ge_atTop 1,delay hr,Resample.large 8,
    Resample.full 8 (by norm_num : (0:ℝ)<1),Resample.full 8 ep,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (7+30*B))]
    with d hd hr' hg ht hf he
  refine ⟨hd,hf.1,?_⟩
  intro N sz P hst
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ : blend N R d P + blend N R d (fun x n => ¬P x n) = ∑ s ∈ times d, prob d s := by
    rw [blend,blend,←sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    rw [←mul_add,complement (Clock.step sz (le_refl ε) hs rfl).hm,mul_one]
  have h₂ : 1-1/(d:ℝ)^8 ≤ ∑ s ∈ times d, prob d s := hf.1
  have h₃ : (6+30*B)/(d:ℝ)^8 + 1/(d:ℝ)^8 ≤ 1/(d:ℝ)^7 := by
    rw [←add_div,pow_succ (d:ℝ) 7,←div_div]
    field_simp
    linarith only [he]
  apply abs_le.mpr
  have h₄ {Q : Test} (hq : Stable Q) := limit hq sz hr' hg ht.2 hm hB
  exact ⟨by linarith only [h₃,h₄ hst,show (0:ℝ) ≤ 1/d^8 by positivity],
    by linarith only [h₁,h₂,h₃,h₄ hst.neg,complement sz.hn R 0 P]⟩

#print axioms setup
end Bounds.Tag
