import Bounds.LadderPolicyTransfer
import Bounds.LadderTaoJoint

/-!
# Arbitrary test events under one random change of scale
-/

noncomputable section
namespace Bounds.Plan
open Real Density Finset Clock Resample Variable Filter
open scoped Classical

variable {N R d s : ℕ} {B : ℝ}

def blend (N R d : ℕ) (P : Accept) :=
  ∑ s ∈ times d, prob d s*freq (nextN N d s) R (s+d) P

theorem total_le (d : ℕ) : (∑ s ∈ times d, prob d s) ≤ 1 := clock_upper d ε

def Setup (R d : ℕ) : Prop :=
  1 ≤ d ∧ Full d ε (1/(d:ℝ)^8) ∧
    ∀ N, Size N d → ∀ P : Accept, |freq N R 0 P - blend N R d P| ≤ 1/(d:ℝ)^7

theorem limit (P : Accept) (sz : Size N d) (hr : Delay R d)
    (hg : 2*(d:ℝ)^8 ≤ 2^d) (ht : Full (9*d) 1 (1/(d:ℝ)^8))
    (hm : Mix 9 B) (hb : 0<B) :
    blend N R d P ≤ freq N R 0 P + (6+30*B)/(d:ℝ)^8 := by
  have h₁ : blend N R d P ≤ (∑ s ∈ times d, prob d s*(earned N R d P s + 4/(d:ℝ)^8)) := by
    refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (prob_nn ..)
    have hn := (Clock.step sz (le_refl ε) hs rfl).hm
    linarith only [budget (R:=R) P sz hg hs ht,other (fun n => ¬P n) sz hr hs,
      complement hn R (s+d) P,show (2:ℝ)/d^8+2/d^8=4/d^8 by ring]
  simp only [mul_add,sum_add_distrib,←sum_mul] at h₁
  apply h₁.trans
  have h₂ := mul_le_mul_of_nonneg_right (total_le d) (by positivity : 0 ≤ (4:ℝ)/d^8)
  apply le_trans (add_le_add (top P sz hr hm) h₂)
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
  intro N sz P
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ : blend N R d P + blend N R d (fun n => ¬P n) = ∑ s ∈ times d, prob d s := by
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
  have h₄ (Q : Accept) := limit Q sz hr' hg ht.2 hm hB
  exact ⟨by linarith only [h₃,h₄ P,show (0:ℝ) ≤ 1/d^8 by positivity],
    by linarith only [h₁,h₂,h₃,h₄ (fun n => ¬P n),complement sz.hn R 0 P]⟩

#print axioms setup
end Bounds.Plan
