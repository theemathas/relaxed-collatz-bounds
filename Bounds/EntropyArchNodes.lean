import Bounds.EntropyArchCost
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Close powers give close roots and a normalized grid of real nodes.
Its exponent is the denominator of the rational approximation. -/

noncomputable section
namespace Bounds.Entropy.Arch
open Finset Real

variable {u x y : ℝ} {i j m n b M : ℕ}

/-- Taking positive roots loses no relative precision. -/
theorem close_root (hx : 0 ≤ x) (hy : 0 < y) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (h : |x^n - y^n| * t ≤ y^n) : |x-y| * t ≤ y := by
  rw [← geom_sum₂_mul,abs_mul,mul_assoc] at h
  have h₀ : y^(n-1) ≤ |∑ i ∈ range n, x^i * y^(n-1-i)| := by
    refine le_trans ?_ (le_abs_self _)
    simpa using single_le_sum (f := fun i => x^i * y^(n-1-i))
      (fun _ _ => by positivity) (mem_range.mpr hn)
  apply le_of_mul_le_mul_left _ (pow_pos hy (n-1))
  rw [← pow_succ,Nat.sub_add_cancel hn]
  exact (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans h

theorem close_power (hx : 0 ≤ x) (hx' : x ≤ 4) {t : ℝ}
    (ht : 0 ≤ t) (h : |x-3| * t ≤ 3) (n : ℕ) :
    |x^n - 3^n| * t ≤ 2^(3*n+2) := by
  rw [← geom_sum₂_mul,abs_mul,mul_assoc]
  have h₀ : |∑ i ∈ range n, x^i * 3^(n-1-i)| ≤ (2:ℝ)^(3*n) := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i ∈ range n, (4:ℝ)^n := by
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        rw [abs_of_nonneg (by positivity)]
        refine (mul_le_mul (pow_le_pow_left₀ hx hx' _)
          (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) (by norm_num : (3:ℝ)≤4) _)
          (by positivity) (by positivity)).trans ?_
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        have h₂ : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        refine (mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ 4^n by positivity)).trans ?_
        rw [← mul_pow,pow_mul]
        norm_num
  rw [pow_add]
  exact mul_le_mul h₀ (h.trans (by norm_num)) (by positivity) (by positivity)

structure Grid (u : ℝ) (b M : ℕ) : Prop where
  hm : 0 < M
  hb : 32*M ≤ b
  hu : 1 ≤ u
  hu₂ : u^b = 2

def width (b M : ℕ) : ℝ := 32*M / b

def nodes (u : ℝ) (b M i : ℕ) : ℝ := (u^i - 1) / width b M

namespace Grid

variable (h : Grid u b M)
include h

lemma pos : (0:ℝ) < u := zero_lt_one.trans_le h.hu

lemma positive : (0:ℝ) < b := by
  have := h.hb
  have := h.hm
  exact_mod_cast (show 0 < b by omega)

lemma width_pos : 0 < width b M := by
  have := h.hm
  have := h.positive
  unfold width
  positivity

lemma width_le : width b M ≤ 1 :=
  (div_le_one h.positive).mpr (by exact_mod_cast h.hb)

lemma upper (hi : i ≤ b) : u^i ≤ 2 :=
  (pow_le_pow_right₀ h.hu hi).trans_eq h.hu₂

private lemma linear (hi : i ≤ b) :
    (i:ℝ) * (u-1) ≤ u^i - 1 ∧ u^i - 1 ≤ 2 * i * (u-1) := by
  have hu := h.hu
  rw [← geom_sum_mul]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hu)
    simpa using sum_le_sum (s := range i) (f := fun _ => (1:ℝ))
      (g := fun j => u^j) (fun _ _ => one_le_pow₀ hu)
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hu)
    simpa [mul_comm] using sum_le_sum (s := range i) (f := fun j => u^j)
      (g := fun _ => (2:ℝ)) (fun j hj => h.upper ((mem_range.mp hj).le.trans hi))

lemma ratio (hi : i < M) : 1 ≤ u^i / width b M ∧ u^i / width b M ≤ b := by
  constructor
  · exact (one_le_div h.width_pos).mpr (h.width_le.trans (one_le_pow₀ h.hu))
  · rw [div_le_iff₀ h.width_pos,width,mul_div_cancel₀ _ h.positive.ne']
    have h₁ := h.hb
    have h₂ : (1:ℝ) ≤ M := by exact_mod_cast h.hm
    exact (h.upper (by omega)).trans (by linarith only [h₂])

lemma upper_node (hi : i < M) : u^i ≤ 1 + 2*M / (b:ℝ) := by
  have h₁ := h.hb
  have h₂ := (h.linear (show i ≤ b by omega)).2
  have h₃ := (h.linear (le_refl b)).1
  rw [h.hu₂] at h₃
  rw [← sub_le_iff_le_add',le_div_iff₀ h.positive]
  linarith only [mul_le_mul_of_nonneg_right h₂ h.positive.le,
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) i),
    show (i:ℝ) ≤ M by exact_mod_cast hi.le]

lemma spaced : Spaced (nodes u b M) M := by
  have h₀ := h.hb
  constructor
  · intro i hi
    unfold nodes
    constructor
    · exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ h.hu)) h.width_pos.le
    · rw [div_le_iff₀ h.width_pos,width]
      linarith only [h.upper_node hi,
        show 32*(M:ℝ)/b = 16*(2*M/(b:ℝ)) by ring]
  · intro i j hij hj
    have h₁ := (h.linear (le_refl b)).2
    rw [h.hu₂] at h₁
    have h₂ := (h.linear (show j-i ≤ b by omega)).1
    rw [Nat.cast_sub hij.le] at h₂
    have h₃ : u^(j-i) - 1 ≤ u^j - u^i := by
      have h₃ := le_mul_of_one_le_right
        (sub_nonneg.mpr (one_le_pow₀ (n := j-i) h.hu)) (one_le_pow₀ (n := i) h.hu)
      rwa [sub_mul,one_mul,←pow_add,Nat.sub_add_cancel hij.le] at h₃
    have h₄ : (j:ℝ) - i ≤ 2*b*(u^j-u^i) := by
      linarith only [mul_le_mul_of_nonneg_left h₁
        (sub_nonneg.mpr (Nat.cast_le.mpr hij.le)),
        mul_le_mul_of_nonneg_left (h₂.trans h₃) h.positive.le]
    have hm : (0:ℝ) < M := by exact_mod_cast h.hm
    unfold nodes width
    refine h₄.trans_eq ?_
    have := h.positive
    field_simp
    ring

lemma radius {I : ℕ} (hi : i < M) (hn : n ≤ 3*b*I) :
    (u^i + width b M)^n ≤ 2^(204*M*I) := by
  have hw := h.width_pos
  have hu := h.pos
  have hb := h.positive
  calc
    _ ≤ exp (34*M / (b:ℝ)) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      refine le_trans ?_ (Real.add_one_le_exp _)
      unfold width
      refine (add_le_add_left (h.upper_node hi) _).trans_eq ?_
      ring
    _ ≤ exp ((102*M*I:ℕ) * (1:ℝ)) := by
      rw [← exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      rw [← mul_div_assoc,div_le_iff₀ hb]
      have hn' : (n:ℝ) ≤ 3*b*I := by exact_mod_cast hn
      linarith only [mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) M)]
    _ ≤ _ := by
      rw [Real.exp_nat_mul,show 204*M*I = 2*(102*M*I) by ring,pow_mul (2:ℝ)]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_three]) _

end Grid
end Bounds.Entropy.Arch
