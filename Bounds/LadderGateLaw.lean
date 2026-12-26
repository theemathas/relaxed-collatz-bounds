import Bounds.LadderGate
import Bounds.LadderTaoJoint

/-!
# Arbitrary test events under one random change of scale
-/

noncomputable section
namespace Bounds.Gate
open Real Density Finset Clock Resample Variable Filter Plan
open scoped Classical

variable {N d s : ℕ} {B : ℝ}

def blend (N d : ℕ) (P : Plan.Accept) :=
  ∑ s ∈ times d, prob d s*freq P (nextN N d s)

theorem total_le (d : ℕ) : (∑ s ∈ times d, prob d s) ≤ 1 := clock_upper d ε

def Setup (d : ℕ) : Prop :=
  1 ≤ d ∧ Full d ε (1/(d:ℝ)^8) ∧
    ∀ N, Size N d → ∀ P : Plan.Accept, Stable d P → |freq P N - blend N d P| ≤ 1/(d:ℝ)^7

theorem limit {P : Plan.Accept} (hp : Stable d P) (sz : Size N d) (hr : Light d)
    (hg : 2*(d:ℝ)^8 ≤ 2^d) (ht : Full (9*d) 1 (1/(d:ℝ)^8))
    (hm : Mix 9 B) (hb : 0<B) :
    blend N d P ≤ freq P N + (8+30*B)/(d:ℝ)^8 := by
  have h₁ : blend N d P ≤ (∑ s ∈ times d, prob d s*(earned N d P s + 5/(d:ℝ)^8)) := by
    refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (prob_nn ..)
    have hn := (Clock.step sz (le_refl ε) hs rfl).hm
    linarith only [budget P sz hg hs ht,other hp.neg sz hr hs,
      complement hn P,show (2:ℝ)/d^8+3/d^8=5/d^8 by ring]
  simp only [mul_add,sum_add_distrib,←sum_mul] at h₁
  apply h₁.trans
  have h₂ := mul_le_mul_of_nonneg_right (total_le d) (by positivity : 0 ≤ (5:ℝ)/d^8)
  apply le_trans (add_le_add (top hp sz hr hm) h₂)
  have hd : 0 < (d:ℝ) := by exact_mod_cast sz.hd
  push_cast
  rw [show 30*(d:ℝ)*(B/(9*d:ℝ)^9) = (30*B/9^9)/(d:ℝ)^8 by field_simp]
  rw [one_mul]
  simp only [add_assoc,←add_div]
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hb]) (by positivity)) _

theorem setup : ∀ᶠ d : ℕ in atTop, Setup d := by
  obtain ⟨B,hB,hm⟩ := Tao.joint 9
  filter_upwards [eventually_ge_atTop 1,light,Resample.large 8,
    Resample.full 8 (by norm_num : (0:ℝ)<1),Resample.full 8 ep,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (9+30*B))]
    with d hd hr' hg ht hf he
  refine ⟨hd,hf.1,?_⟩
  intro N sz P hp'
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ : blend N d P + blend N d (fun n => ¬P n) = ∑ s ∈ times d, prob d s := by
    rw [blend,blend,←sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    rw [←mul_add,complement (Clock.step sz (le_refl ε) hs rfl).hm,mul_one]
  have h₂ : 1-1/(d:ℝ)^8 ≤ ∑ s ∈ times d, prob d s := hf.1
  have h₃ : (8+30*B)/(d:ℝ)^8 + 1/(d:ℝ)^8 ≤ 1/(d:ℝ)^7 := by
    rw [←add_div,pow_succ (d:ℝ) 7,←div_div]
    field_simp
    linarith only [he]
  apply abs_le.mpr
  have h₄ {Q : Plan.Accept} (hq : Stable d Q) := limit hq sz hr' hg ht.2 hm hB
  exact ⟨by linarith only [h₃,h₄ hp',show (0:ℝ) ≤ 1/d^8 by positivity],
    by linarith only [h₁,h₂,h₃,h₄ hp'.neg,complement sz.hn P]⟩


/-- For each target scale, control of invariant events on one band
transfers to all larger intervals. -/
theorem globalize :
    ∀ᶠ z : ℕ in atTop, ∀ (P : Plan.Accept) (D : ℝ),
      (∀ d : ℕ, z≤d → Stable d P) →
      (∀ N : ℕ, 10*z ≤ log N → log N ≤ 2000*z → freq P N ≤ D) →
      ∀ N : ℕ, 10*z ≤ log N → freq P N ≤ D+1/z := by
  obtain ⟨z₀,hz₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (10^12)).and
      (setup.and (high_scale.eventually (eventually_ge_atTop 1))))
  filter_upwards [eventually_ge_atTop z₀] with z hz P D hs hb N hn
  have hZ : 0<z := by have := (hz₀ z hz).1;omega
  have hp : 0<(z:ℝ) := by positivity
  suffices hh : freq P N + 1/(1+log N) ≤ D+1/z by
    exact le_trans (le_add_of_nonneg_right
      (by have := log_nat_nonneg N; positivity)) hh
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hN : 0<N := by
      by_contra! h
      simp only [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hn
      linarith only [hn,hp]
    have h' : z≤N := by
      exact_mod_cast (show (z:ℝ)≤N by
        linarith only [hn,hp,log_le_sub_one_of_pos (Nat.cast_pos.mpr hN)])
    let d := Resample.scale N
    have sz := sized hN (hz₀ N (hz.trans h')).2.2
    rcases lt_or_ge d z with hd|hd
    · apply add_le_add (hb N hn _) (one_div_le_one_div_of_le hp
        (by linarith only [hn,hp]))
      have hdz : (d:ℝ) ≤ z := by exact_mod_cast hd.le
      linarith only [sz.hi,hdz]
    obtain ⟨h₁,h₂,_⟩ := hz₀ d (hz.trans hd)
    have h₃ : 10^12 ≤ (d:ℝ) := by exact_mod_cast h₁
    have h₄ : (z:ℝ) ≤ d := by exact_mod_cast hd
    let H := D+1/z-1/(1+log N)-10^6/(d:ℝ)^3
    have h₅ (s : ℕ) (ha : s ∈ times d) : freq P (nextN N d s) ≤ H := by
      have hh := Clock.step sz (le_refl ε) ha rfl
      have hl : 10*z ≤ log (nextN N d s) := by linarith only [hh.lo,hh.low,h₄,hp]
      unfold H
      linarith only [ih _ hh.lt hl,gap hh h₃]
    have hm : 2*d ∈ times d := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      push_cast
      rw [sub_self,abs_zero]
      exact mul_nonneg Plan.ep.le (Nat.cast_nonneg _)
    have hH := (nonneg _ _).trans (h₅ _ hm)
    have h₆ : blend N d P ≤ H := by
      apply le_trans (b:=(∑ s ∈ times d, prob d s) * H)
      · rw [sum_mul]
        exact sum_le_sum fun s ha => mul_le_mul_of_nonneg_left (h₅ s ha) (prob_nn ..)
      exact mul_le_of_le_one_left hH (total_le d)
    have h₇ := (abs_le.mp (h₂.2.2 N sz P (hs d hd))).2
    have h₈ : 1/(d:ℝ)^7 ≤ 10^6/(d:ℝ)^3 := by
      have hh : 1≤(d:ℝ) := by linarith only [h₃]
      exact div_le_div₀ (by norm_num) (by norm_num)
        (pow_pos (zero_lt_one.trans_le hh) _) (pow_le_pow_right₀ hh (by decide))
    unfold H at h₆
    linarith only [h₆,h₇,h₈]

#print axioms globalize
end Bounds.Gate
