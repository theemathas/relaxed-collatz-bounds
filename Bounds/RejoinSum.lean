import Bounds.RejoinCount

/-! Extension counts for successful fresh-bit continuations. -/
noncomputable section
namespace Bounds.Rejoin
open Density Finset
open scoped Classical

def low (n t : ℕ) := mass (2^n) (fun x => best n x ≤ t)

private theorem low_eq (n t : ℕ) :
    low n t = ∑ x ∈ range (2^n), if best n x ≤ t then 1 else 0 := by
  rw [low,mass_eq]
  exact sum_congr rfl fun x _ => by by_cases h : best n x ≤ t <;> simp [h]

theorem concat (a b s t : ℕ) :
    low a s * low b t ≤ low (a+b) (s+t) := by
  rw [low_eq,low_eq,low_eq,pow_add, sum_chunk, sum_mul]
  apply sum_le_sum
  intro i _
  by_cases hi : best a i ≤ s
  · rw [if_pos hi,one_mul]
    obtain ⟨y,h⟩ := best_run a i
    have hodd : 3^(best a i)%2 ≠ 0 :=
      (Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)).trans_ne (by decide)
    rw [←sum_odd (b:=b) (fun j => if best b j ≤ t then 1 else (0:ℝ))
      (fun _ => by simp only [best_mod]) y (3^(best a i)) hodd]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : best b (y+3^(best a i)*j) ≤ t
    · obtain ⟨z,p⟩ := best_run b (y+3^(best a i)*j)
      have he := (best_le ((runs_plus h j).append p)).trans (Nat.add_le_add hi hj)
      simp only [he,hj,if_true,le_refl]
    rw [if_neg hj]
    split <;> norm_num
  rw [if_neg hi,zero_mul]
  exact sum_nonneg fun _ _ => by split <;> norm_num

private theorem floor_one (n : ℕ) : 1 ≤ low n 0 := by
  have h : best n 0 = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨_,p⟩ := best_run n 0
      exact Nat.eq_zero_of_le_zero ((best_le p.down).trans ih.le)
  rw [low_eq]
  apply le_trans _ (single_le_sum (f:=fun x => if best n x ≤ 0 then 1 else (0:ℝ))
    (fun x _ => by by_cases h : best n x ≤ 0 <;> simp [h])
    (show 0 ∈ range (2^n) from mem_range.mpr (by positivity)))
  simp [h]

private theorem all_low (n : ℕ) : low n n = (2:ℝ)^n := by
  simp [low,mass_eq,best_bound]

theorem extend {s n t : ℕ} (hs : s ≤ n) (ht : s/2 ≤ t) :
    (2:ℝ)^(s/2) * low (n-s) (t-s/2) ≤ low n t := by
  have h : (2:ℝ)^(s/2) ≤ low s (s/2) := by
    have h' := concat (s-s/2) (s/2) 0 (s/2)
    rw [Nat.sub_add_cancel (by omega : s/2 ≤ s),zero_add,all_low] at h'
    exact (le_mul_of_one_le_left (by positivity) (floor_one _)).trans h'
  apply (mul_le_mul_of_nonneg_right h (mass_nonneg ..)).trans
  have h' := concat s (n-s) (s/2) (t-s/2)
  rw [Nat.add_sub_of_le hs,Nat.add_sub_of_le ht] at h'
  exact h'

private theorem factor (m : ℕ) :
    (∑ s ∈ range m, ((s:ℝ)+4)/2^(s/2)) ≤ 26 := by
  have h (k : ℕ) : (∑ s ∈ range (2*k), ((s:ℝ)+4)/2^(s/2)) =
      26 - (8*k+26:ℝ)/2^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega,sum_range_succ,sum_range_succ,ih,
        show (2*k+1)/2=k by omega,show (2*k)/2=k by omega,pow_succ]
      push_cast
      field_simp
      ring
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : m ≤ 2*m))
    (fun _ _ _ => by positivity))
  rw [h]
  exact sub_le_self _ (by positivity)

theorem sum (n t : ℕ) : (∑ s ∈ range (min (n+1) (2*t+2)),
    ((s:ℝ)+4) * low (n-s) (t-s/2)) ≤ 1000*low n t := by
  have h₀ : 0 ≤ low n t := mass_nonneg ..
  apply le_trans _ (mul_le_mul_of_nonneg_right ((factor (min (n+1) (2*t+2))).trans
    (by norm_num : (26:ℝ) ≤ 1000)) h₀)
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  have he := mem_range.mp hs
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact extend (by omega) (by omega))) (by positivity)

#print axioms sum
end Bounds.Rejoin
