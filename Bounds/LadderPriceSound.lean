import Bounds.LadderPriceBlock
import Bounds.LadderPriceCompute
import Bounds.PriceExponential

/-!
# Soundness of a weighted lower certificate

The rational test counts all successful dyadic residues on a
fixed interval of horizons. Soundness needs only the upper
deviation estimate and the chain of weighted first passages.
-/

namespace Bounds.Price.Certificate
open Density Real Filter
open scoped Topology

def lower (c : ℚ) (B : ℕ) : ℚ := (B-2:ℚ)/(B*c)

def check (t c : ℚ) (B C H : ℕ) : Bool :=
  let W := width B C
  decide (2 ≤ c ∧ 2*c*(1+t) ≤ C ∧ 3 ≤ B ∧ 0 < H ∧
    census t c H (W*H) * (2*H*H) * 2^cost B (W+C) ≤ 2^(W*H))

variable {B C H D m a e : ℕ} {t c : ℚ}

theorem check_iff (ht : 0 ≤ (t:ℝ)) :
    check t c B C H = true ↔
      2 ≤ (c:ℝ) ∧ 2*(c:ℝ)*(1+t) ≤ C ∧ 3 ≤ B ∧ 0 < H ∧ Limit t c B C H := by
  unfold check Limit
  simp only [decide_eq_true_eq,← census_eq ht]
  norm_cast

private theorem path_cost (hc : 2 ≤ (c:ℝ)) (hB : 3 ≤ B)
    (hp : (a:ℝ)+(t:ℝ)*e ≤ lower c B * ((B*m*H:ℕ):ℝ)) :
    m*H+ticks t c a e ≤ B*m*H := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hc' : 0 < (c:ℝ) := by linarith
  have ha : (c:ℝ)*(a+(t:ℝ)*e) ≤ (B-2:ℝ)*m*H := by
    unfold lower at hp
    push_cast at hp
    rw [show (B-2:ℝ)/(B*c)*(B*m*H) = ((B-2)*m*H)/c by field_simp] at hp
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hc').mp hp)
  have h₀ : m*H ≤ B*m*H := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  apply (Nat.add_le_add_left _ _).trans_eq (Nat.add_sub_of_le h₀)
  apply Nat.ceil_le.mpr
  rw [Nat.cast_sub h₀]
  push_cast
  linarith [show 0 ≤ (m:ℝ)*H by positivity]

private theorem false_total {M : ℕ} (P Q : ℕ → Prop)
    (hc : ∀ i, P i ∨ Q i)
    (hp : mass (2^M) P ≤ (2:ℝ)^M / 2)
    (hq : mass (2^M) Q ≤ (2:ℝ)^M / 4) : False := by
  have he : mass (2^M) (fun i => P i ∨ Q i) = (2:ℝ)^M := by
    rw [mass_eq]
    simp [hc]
  have h := mass_or (2^M) P Q
  linarith only [he,hp,hq,h,show (0:ℝ)<2^M by positivity]

theorem sound (ht : 0 ≤ (t:ℝ)) (h : check t c B C H = true) :
    (lower c B:ℝ) ≤ μ t := by
  obtain ⟨hc,hC,hB,hH,hl⟩ := (check_iff ht).mp h
  by_contra! hmu
  obtain ⟨r,hr,htail⟩ := over_bound _ ht hmu
  have he : Tendsto (fun b : ℕ => 2*exp (-r*b)) atTop (𝓝 0) := by
    have h' := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
    simpa [Function.comp_def,neg_mul] using h'.const_mul 2
  obtain ⟨b,hb⟩ := eventually_atTop.mp (htail.and (he.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))))
  let m := b+2
  let j := B*m*H
  let D := lo t c H m (B*m) (B*m)+(width B C+C)*H+j
  have hj : b ≤ j := by
    have hm : b ≤ m := by unfold m; omega
    exact (hm.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < B))).trans
      (Nat.le_mul_of_pos_right _ hH)
  have hD : j ≤ D := Nat.le_add_left ..
  obtain ⟨h₁,h₂⟩ := hb j hj
  apply false_total (Over t (lower c B) j) (Many B 2 m (Seen t c H (width B C))) (M:=D)
  · intro x
    by_cases h : Over t (lower c B) j x
    · exact Or.inl h
    have hx : A t j x ≤ lower c B * (j:ℝ) := le_of_not_gt h
    obtain ⟨a,y,e,hy,hcost⟩ := A_run t ht j x
    have ha : a ≤ j := Nat.cast_le (α:=ℝ) |>.mp
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (t:ℝ)*e)).trans
        (hcost.symm.trans_le (A_bound t ht j x)))
    rw [hcost] at hx
    exact Or.inr (segments ht hc hC hH (by omega) hy ha (path_cost hc hB hx))
  · have hh := h₁ (2^D)
    push_cast at hh
    have h₃ : (2:ℝ)^j ≤ 2^D := pow_le_pow_right₀ (by norm_num) hD
    have h₄ : 2*exp (-r*j) < 1/2 := h₂
    linarith only [hh,mul_le_mul_of_nonneg_right h₃ (exp_pos (-r*j)).le,
      mul_lt_mul_of_pos_left h₄ (by positivity : (0:ℝ)<2^D)]
  · refine (seen_bound ht hc hC hH hl (Nat.le_add_right ..)).trans ?_
    rw [show (2:ℝ)^D / 4 = 2^D * (1/4:ℝ) by ring]
    have hh : (4:ℝ) ≤ 2^m := by
      exact (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num)
        (show 2 ≤ m by unfold m; omega))
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hh) (by positivity)

#print axioms sound

end Bounds.Price.Certificate
