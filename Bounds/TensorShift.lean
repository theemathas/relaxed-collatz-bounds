import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Shift cancellation for a homogeneous polynomial, expressed by a
finite family of integer binomial moments. -/

namespace Bounds.Tensor
open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d k : ℕ}

def factor (a b : ι → ℕ) : ℤ := ∏ i, (Nat.choose (a i) (b i) : ℤ)

def moment (c : κ → ℤ) (p : κ → ι → ℕ) (b : ι → ℕ) : ℤ :=
  ∑ t, c t * factor (p t) b

/-- Vanishing of the k-th derivative for simultaneous translation of
all variables, divided by k factorial. Here d is the total degree. -/
def Cancel (c : κ → ℤ) (p : κ → ι → ℕ) (d k : ℕ) : Prop :=
  ∀ b : ι → ℕ, (∑ i, b i) = d-k → moment c p b = 0

def eval (c : κ → ℤ) (p : κ → ι → ℕ) (z : ι → ℚ) : ℚ :=
  ∑ t, (c t:ℚ) * ∏ i, z i ^ p t i

private lemma step (m s : ℕ) :
    ((m:ℤ)-s)*Nat.choose m s = ((s:ℤ)+1)*Nat.choose m (s+1) := by
  rcases le_or_gt s m with h|h
  · rw [mul_comm, mul_comm ((s:ℤ)+1), ← Int.natCast_sub h]
    exact_mod_cast (Nat.choose_succ_right_eq m s).symm
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show m < s+1 by omega)]

private lemma step_at [DecidableEq ι] (a b : ι → ℕ) (i : ι) :
    ((a i:ℤ)-b i) * factor a b =
      ((b i:ℤ)+1) * factor a (Function.update b i (b i+1)) := by
  let f (u : ι → ℕ) (j : ι) := (Nat.choose (a j) (u j) : ℤ)
  have he : (∏ j ∈ univ.erase i, f (Function.update b i (b i+1)) j) =
      ∏ j ∈ univ.erase i, f b j :=
    prod_congr rfl fun j hj => by simp [f,(mem_erase.mp hj).1]
  have hh (u : ι → ℕ) : factor a u = f u i * ∏ j ∈ univ.erase i, f u j :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  rw [hh,hh,he,←mul_assoc,←mul_assoc]
  simp only [f, Function.update_self, step]

variable {c : κ → ℤ} {p : κ → ι → ℕ}

private lemma step_moment [DecidableEq ι] (hd : ∀ t, (∑ i, p t i) = d)
    (b : ι → ℕ) :
    ((d:ℤ) - ∑ i, (b i:ℤ)) * moment c p b =
      ∑ i, ((b i:ℤ)+1) * moment c p (Function.update b i (b i+1)) := by
  unfold moment
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [←hd t,Nat.cast_sum,←sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm _ (c t),step_at,mul_left_comm]

lemma Cancel.lower (hd : ∀ t, (∑ i, p t i) = d) (hc : Cancel c p d k)
    (b : ι → ℕ) (hb : (∑ i, b i) ≤ d-k) : moment c p b = 0 := by
  classical
  by_cases he : (∑ i, b i) = d-k
  · exact hc _ he
  have h : ∑ i, b i < d := by omega
  have hh : (d:ℤ) - ∑ i, (b i:ℤ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast h.ne')
  suffices ((d:ℤ) - ∑ i, (b i:ℤ)) * moment c p b = 0 from (mul_eq_zero.mp this).resolve_left hh
  rw [step_moment hd]
  apply sum_eq_zero
  intro i _
  have hs : (∑ j, Function.update b i (b i+1) j) = (∑ j, b j)+1 := by
    rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ b (mem_univ i),Function.update_self]
    rw [show (∑ j ∈ univ.erase i, Function.update b i (b i+1) j) =
      ∑ j ∈ univ.erase i, b j from
      sum_congr rfl fun _ hj => Function.update_of_ne (mem_erase.mp hj).1 _ _]
    omega
  rw [Cancel.lower hd hc _ (by rw [hs]; omega),mul_zero]
termination_by d - ∑ i, b i
decreasing_by rw [hs]; omega

private lemma one_expand {a : ℕ} (ha : a ≤ d) (x y : ℚ) :
    (x+y)^a = ∑ j : Fin (d+1), (Nat.choose a j.val:ℚ)*x^(a-j.val)*y^j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (Nat.choose a j:ℚ)*x^(a-j)*y^j)]
  rw [←sum_subset (range_mono (Nat.succ_le_succ ha)) (f:=fun j =>
    (Nat.choose a j:ℚ)*x^(a-j)*y^j) (fun j _ hj => by
      simp [Nat.choose_eq_zero_of_lt (show a < j by rw [mem_range] at hj; omega)])]
  rw [add_comm,add_pow]
  exact sum_congr rfl fun _ _ => by ring

private lemma incompatible {a b : ι → ℕ} (h : ¬∀ i, b i ≤ a i) : factor a b = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt (not_le.mp hi)])

private lemma one_term {a : ι → ℕ} (ha : (∑ i, a i) = d)
    (b : ι → ℕ) (x : ℚ) (e : ι → ℚ) :
    (∏ i, ((Nat.choose (a i) (b i):ℚ)*x^(a i-b i)*e i^b i)) =
      (factor a b:ℚ)*x^(d-∑ i, b i)*∏ i, e i^b i := by
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum]
  by_cases h : ∀ i, b i ≤ a i
  · rw [sum_tsub_distrib _ (fun i _ => h i),ha]
    simp [factor]
  · rw [incompatible h]
    have hz : (∏ i, (Nat.choose (a i) (b i):ℚ)) = 0 := by
      simpa [factor] using congrArg (Int.cast (R:=ℚ)) (incompatible h)
    simp [hz]

private abbrev Cube (ι : Type) (d : ℕ) := ι → Fin (d+1)
private def vec (b : Cube ι d) (i : ι) := (b i).val

private lemma expand [DecidableEq ι] {a : ι → ℕ} (ha : (∑ i, a i) = d)
    (x : ℚ) (e : ι → ℚ) :
    (∏ i, (x+e i)^a i) =
      ∑ b : Cube ι d, ((factor a (vec b):ℚ)*x^(d-∑ i, vec b i)*∏ i, e i^vec b i) := by
  have hu (i) : a i ≤ d := (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq ha
  rw [prod_congr rfl (fun i _ => one_expand (hu i) x (e i)),Fintype.prod_sum]
  exact sum_congr rfl fun b _ => one_term ha (vec b) x e

private lemma mass [DecidableEq ι] {a : ι → ℕ} (ha : (∑ i, a i) = d) :
    (∑ b : Cube ι d, (factor a (vec b):ℚ)) = 2^d := by
  simpa [prod_pow_eq_pow_sum, ha, one_add_one_eq_two] using (expand ha 1 (fun _ => 1)).symm

private lemma factor_pos (a b : ι → ℕ) : 0 ≤ (factor a b:ℚ) := by
  simp only [factor, Int.cast_prod, Int.cast_natCast]
  exact prod_nonneg fun _ _ => Nat.cast_nonneg _

variable {X H : ℕ} {x : ℚ} {e : ι → ℚ}

private lemma trunc_term {a b : ι → ℕ} (ha : (∑ i, a i) = d)
    (hb : d-k < ∑ i, b i) (hx : |x| ≤ 2^X) (he : ∀ i, |e i| ≤ 2^H) :
    |(factor a b:ℚ)*x^(d-∑ i, b i)*∏ i, e i^b i| ≤
      factor a b * ((2:ℚ)^(X*(k-1)) * 2^(H*d)) := by
  by_cases h : ∀ i, b i ≤ a i
  · have hp := (sum_le_sum (fun i _ => h i)).trans_eq ha
    rw [abs_mul,abs_mul,abs_of_nonneg (factor_pos _ _),mul_assoc,abs_pow,abs_prod]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      (factor_pos _ _)
    · rw [pow_mul]
      exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))
    calc
      _ ≤ ∏ i, ((2:ℚ)^H)^b i := by
        apply prod_le_prod (fun _ _ => abs_nonneg _)
        intro i _
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (he i) _
      _ ≤ _ := by
        rw [prod_pow_eq_pow_sum,pow_mul]
        exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hp
  · simp [incompatible h]

theorem upper {A : ℕ} (hd : ∀ t, (∑ i, p t i) = d) (hc : Cancel c p d k)
    (hx : |x| ≤ 2^X) (he : ∀ i, |e i| ≤ 2^H)
    (ha : (∑ t, (c t).natAbs) ≤ 2^A) :
    |eval c p (fun i => x+e i)| ≤ 2^(A+d+X*(k-1)+H*d) := by
  classical
  let S := univ.filter (fun b : Cube ι d => d-k < ∑ i, vec b i)
  let f (b : Cube ι d) := x^(d-∑ i, vec b i)*∏ i, e i^vec b i
  have h' : eval c p (fun i => x+e i) =
      ∑ t, (c t:ℚ) * ∑ b ∈ S, (factor (p t) (vec b):ℚ) * f b := by
    have hu (t) := expand (hd t) x e
    unfold eval f
    simp_rw [hu,mul_sum,← mul_assoc]
    rw [sum_comm, sum_comm (s:=univ) (t:=S)]
    apply Eq.symm
    apply sum_subset (subset_univ _)
    intro b _ hb
    have hz := Cancel.lower hd hc (vec b)
      (le_of_not_gt (fun h => hb (mem_filter.mpr ⟨mem_univ _, h⟩)))
    rw [← sum_mul,←sum_mul]
    have hz' := congrArg (Int.cast (R:=ℚ)) hz
    simp only [moment,Int.cast_sum,Int.cast_mul,Int.cast_zero] at hz'
    rw [hz',zero_mul,zero_mul]
  rw [h']
  apply (abs_sum_le_sum_abs _ _).trans
  let Q := (2:ℚ)^(X*(k-1))*2^(H*d)
  have hq : 0 ≤ Q := by unfold Q; positivity
  calc
    _ ≤ ∑ t, ((c t).natAbs:ℚ) * (2^d*Q) := by
      apply sum_le_sum
      intro t _
      rw [abs_mul,← Int.cast_abs,← Nat.cast_natAbs]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (abs_sum_le_sum_abs _ _).trans
      rw [← mass (hd t), sum_mul]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun b _ _ => mul_nonneg (factor_pos _ _) hq))
      apply sum_le_sum
      intro b hb
      unfold f
      rw [←mul_assoc]
      exact trunc_term (hd t) (mem_filter.mp hb).2 hx he
    _ ≤ _ := by
      rw [←sum_mul,←Nat.cast_sum]
      refine (mul_le_mul_of_nonneg_right (by exact_mod_cast ha :
        (↑(∑ t, (c t).natAbs):ℚ) ≤ 2^A) (by positivity : 0 ≤ 2^d*Q)).trans_eq ?_
      unfold Q
      rw [pow_add,pow_add,pow_add]
      ring

end Bounds.Tensor
