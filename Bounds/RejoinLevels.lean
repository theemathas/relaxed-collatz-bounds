import Bounds.LadderReturn
import Bounds.BasinMean

/-! Use a separate intermediate horizon for each dyadic level
attained by the optimum. The crossing by a final optimal trajectory
cannot precede that horizon. -/
noncomputable section
namespace Bounds.Rejoin
open RelaxedCollatz Density Speed
open scoped Classical

variable {i x j s t n m E : ℕ}

def changeUp (x i s : ℕ) := best (i+s) x - best i x

def prof (x i s : ℕ) := ratio (changeUp x i s) s

def cut (x i j : ℕ) : ℕ :=
  if h : ∃ s, (2:ℚ)^(2*j+1) ≤ prof x i s then Nat.find h else 0

lemma prof0 (x i : ℕ) : prof x i 0 = 1 := by simp [prof,changeUp,ratio]

lemma profStep (x i s : ℕ) : prof x i (s+1) ≤ 2*prof x i s := by
  have ht : changeUp x i s ≤ changeUp x i (s+1) :=
    Nat.sub_le_sub_right (best_mono (by omega) _) _
  unfold prof ratio
  rw [pow_succ',←mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) ht)

lemma cut_spec (h : (2:ℚ)^(2*j+1) ≤ prof x i s) :
    cut x i j ≤ s ∧ (2:ℚ)^(2*j+1) ≤ prof x i (cut x i j) ∧
    prof x i (cut x i j) ≤ 2^(2*j+2) := by
  have ht : ∃ s, (2:ℚ)^(2*j+1) ≤ prof x i s := ⟨_,h⟩
  rw [cut,dif_pos ht]
  refine ⟨Nat.find_min' ht h,Nat.find_spec ht,?_⟩
  have hp : 0 < Nat.find ht := by
    by_contra! hn
    have hu := Nat.find_spec ht
    rw [Nat.eq_zero_of_le_zero hn,prof0] at hu
    exact (one_lt_pow₀ (by norm_num : (1:ℚ) < 2) (by omega : 2*j+1 ≠ 0)).not_ge hu
  have hh := lt_of_not_ge (Nat.find_min ht (show Nat.find ht-1 < Nat.find ht by omega))
  apply le_trans (b:=2*prof x i (Nat.find ht-1))
  · simpa only [Nat.sub_add_cancel hp] using profStep x i (Nat.find ht-1)
  rw [pow_succ' _ (2*j+1)]
  exact mul_le_mul_of_nonneg_left hh.le (by norm_num)

def ready (x i n s E : ℕ) :=
  Gate (n-s) (best (i+n) x - best (i+s) x) (value x (best (i+s) x) (i+s)) E

lemma scale_value (x i s : ℕ) :
    prof x i s * value x (best (i+s) x) (i+s) = value x (best i x) i := by
  have he : best (i+s) x = best i x + changeUp x i s := by
    unfold changeUp
    exact (Nat.add_sub_of_le (best_mono (by omega) x)).symm
  unfold prof value ratio
  rw [he,pow_add,pow_add]
  field_simp

theorem cut_ready (h₀ : 2^(2*j+1) ≤ prof x i (cut x i j))
    (g : Cross x i n (changeUp x i n) (prof x i (cut x i j)) E) :
    ready x i n (cut x i j) E := by
  let s := cut x i j
  obtain ⟨k,p,y,hk,hp,ha,hb,hl,hu,hy,hbest,w⟩ := g
  have hq : changeUp x i k ≤ p := by
    have := best_le w
    unfold changeUp;omega
  have hs : s ≤ k := by
    apply (cut_spec ((h₀.trans ha).trans
      (show ratio p k ≤ prof x i k from div_le_div_of_nonneg_left
        (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) hq)))).1
  have hc : changeUp x i s ≤ p := le_trans
    (Nat.sub_le_sub_right (best_mono (by omega : i+s ≤ i+k) x) _) hq
  have he : ratio p k = prof x i s * ratio (p-changeUp x i s) (k-s) := by
    rw [prof,←ratio_append,Nat.add_sub_of_le hc,Nat.add_sub_of_le hs]
  have hpos : 0 < prof x i s := ratio_pos ..
  have htime : changeUp x i n = changeUp x i s + (best (i+n) x-best (i+s) x) := by
    have := best_mono (by omega : i+s ≤ i+n) x
    have := best_mono (by omega : i ≤ i+s) x
    unfold changeUp;omega
  rw [he] at ha hb hl hu
  rw [mul_assoc,←scale_value x i s] at hl
  rw [mul_assoc,←scale_value x i s] at hu
  change ready x i n s E
  refine ⟨k-s,p-changeUp x i s,y,by omega,by omega,?_,?_,?_,?_,fun h => hy (by omega),?_⟩
  · exact le_of_mul_le_mul_left (by rw [mul_one];exact ha) hpos
  · exact le_of_mul_le_mul_left (by rw [mul_comm _ (2:ℚ)];exact hb) hpos
  · exact le_of_mul_le_mul_left hl hpos
  · apply le_of_mul_le_mul_left _ hpos
    rw [mul_add]
    exact hu
  · rw [show n-s-(k-s) = n-k by omega]
    exact hbest.trans (by omega)

end Bounds.Rejoin
