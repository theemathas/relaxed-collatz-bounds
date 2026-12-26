import Bounds.EntropyArchNodes
import Bounds.EntropyPadicMoment

/-! A real polynomial matching the integer moments up to a controlled
error. Its coefficients after translation are bounded at all orders. -/

noncomputable section
namespace Bounds.Entropy.Arch
open Finset Polynomial

variable {ι : Type} [Fintype ι] {c z : ι → ℤ} {n : ι → ℕ}
    {I b M m E L v S : ℕ} {u w : ℝ}

def aux (w : ℝ) (c : ι → ℤ) (n : ι → ℕ) : ℝ[X] :=
  ∑ i, C ((c i:ℝ)*w^(n i)) * (X + C (1/w))^(n i)

private lemma coeff_aux (w : ℝ) (u : ℝ) (s : ℕ) :
    (taylor ((u-1)/w) (aux w c n)).coeff s =
      ∑ i, ((c i:ℝ)*w^(n i)) * ((u/w)^(n i-s)*(n i).choose s) := by
  rw [aux,map_sum,finset_sum_coeff]
  apply sum_congr rfl
  intro i _
  rw [taylor_mul,taylor_C,taylor_pow,map_add,taylor_X,taylor_C,add_assoc,
    ← map_add,← add_div,sub_add_cancel,coeff_C_mul,coeff_X_add_C_pow]

private lemma coeff_scaled (hw : 0 < w) (u : ℝ) (s : ℕ) :
    (u/w)^s * (taylor ((u-1)/w) (aux w c n)).coeff s =
      ∑ i, ((c i:ℝ)*(n i).choose s) * u^(n i) := by
  rw [coeff_aux w,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hs : s ≤ n i
  · have h : (u/w)^s * (u/w)^(n i-s) * w^(n i) = u^(n i) := by
      rw [← pow_add,Nat.add_sub_of_le hs,←mul_pow,div_mul_cancel₀ _ hw.ne']
    convert congrArg (fun r : ℝ => (c i:ℝ) * (n i).choose s * r) h using 1
    ring
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hs)]

private lemma binomial (hw : 0 < w) (hu : 0 ≤ u) (n s : ℕ) :
    w^n * ((u/w)^(n-s) * n.choose s) ≤ (u+w)^n := by
  have h : w * (1+u/w) = u+w := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ hw.ne',add_comm]
  rw [← h,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_pow]
  by_cases hs : s ≤ n
  · simpa only [one_pow,one_mul] using
      single_le_sum (f := fun i => (1:ℝ)^i * (u/w)^(n-i) * n.choose i)
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hs))
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hs),Nat.cast_zero,mul_zero]
    exact sum_nonneg (fun _ _ => by positivity)

private lemma coeff_size {a : ℤ} (ha : a.natAbs ≤ 2^E) : |(a:ℝ)| ≤ 2^E := by
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast ha

private lemma sum_bound {N : ℕ} (hI : Fintype.card ι ≤ 2^(2*I)) {f : ι → ℝ}
    (hf : ∀ i, f i ≤ 2^N) : (∑ i, f i) ≤ 2^(2*I+N) := by
  refine (sum_le_sum (s := univ) (fun i _ => hf i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)

lemma coeff_bound (h : Grid u b M) (hm : m < M)
    (hI : Fintype.card ι ≤ 2^(2*I)) (hc : ∀ i, (c i).natAbs ≤ 2^E)
    (hn : ∀ i, n i ≤ 3*b*I) (s : ℕ) :
    |(taylor (nodes u b M m) (aux (width b M) c n)).coeff s| ≤
      2^(2*I+(E+204*M*I)) := by
  have hu := h.pos
  have hw := h.width_pos
  rw [nodes,coeff_aux]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_bound hI
  intro i
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ width b M ^ n i by positivity),
    abs_of_nonneg (by positivity : 0 ≤ (u^m/width b M)^(n i-s) * (n i).choose s),
    mul_assoc,pow_add]
  exact mul_le_mul (coeff_size (hc i))
    ((binomial hw (by positivity) _ _).trans (h.radius hm (hn i)))
    (by positivity) (by positivity)


lemma discrepancy (h : Grid u b M)
    (hI : Fintype.card ι ≤ 2^(2*I)) (hc : ∀ i, (c i).natAbs ≤ 2^E)
    (hn : ∀ i, n i ≤ I*2^(L+2))
    (hz : ∀ i, |(u^m)^(n i) - (z i:ℝ)^m| * 2^v ≤ 2^(6*M*I)) (s : ℕ) :
    |(u^m/width b M)^s * (taylor (nodes u b M m) (aux (width b M) c n)).coeff s -
      (Padic.form c n z m s:ℝ)| * 2^v ≤ 2^(2*I+(E+(I+(L+3)*s)+6*M*I)) := by
  rw [nodes,coeff_scaled h.width_pos,Padic.form]
  push_cast
  rw [← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  rw [sum_mul]
  apply sum_bound hI
  intro i
  have hs : ((n i).choose s:ℝ) ≤ 2^(I+(L+3)*s) := by
    rw [pow_add,pow_mul (2:ℝ) (L+3)]
    exact_mod_cast Padic.choose_bound (hn i) s
  rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((n i).choose s)),mul_assoc,
    pow_add,pow_add (2:ℝ) E]
  exact mul_le_mul (mul_le_mul (coeff_size (hc i)) hs (by positivity) (by positivity))
    (hz i) (by positivity) (by positivity)

end Bounds.Entropy.Arch
