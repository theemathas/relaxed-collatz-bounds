import Bounds.RejoinGate
import Bounds.RejoinSearch

/-! Cover all single crossings by continuations with a bounded shift
and a dyadic divisibility condition on the newly skipped low bits. -/
noncomputable section
namespace Bounds.Rejoin
open RelaxedCollatz Density Speed

variable {n t p k y E : ℕ} {X : ℚ}

def Event (n t s l f : ℕ) (X : ℚ) (E : ℕ) :=
  2^s ∣ 2^42*(⌊27*X⌋₊+f) ∧
  ∃ z : ℕ, best (n-s) z ≤ t-s/2 ∧ |(z:ℚ) - (3^l*X / 2^s)| ≤ (120:ℚ)*E+15

lemma half (hl : ratio p k ≤ 2) : k/2 ≤ p := by
  rw [ratio,div_le_iff₀ (by positivity)] at hl
  have hh : (2:ℚ)^k ≤ 2^(2*p+1) := by
    rw [pow_succ',pow_mul]
    exact hl.trans (by gcongr; norm_num)
  have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp hh
  omega

lemma branch (hy : 0 < p → y%3 ≠ 0) (hr : 1 ≤ ratio p k) (hr' : ratio p k ≤ 2) :
    ∃ s l z, s ≤ k ∧ l ≤ p ∧ l ≤ s+3 ∧ Runs z (p-l) (k-s) y ∧
      (1 ≤ ratio (p-l) (k-s) ∧ ratio (p-l) (k-s) ≤ 60) ∧
      |(z:ℚ)-ratio (p-l) (k-s)*y| ≤ 15 ∧ 2^s ∣ 2^42*⌊27*(ratio p k*y)⌋₊ := by
  by_cases hp : p < 3
  · have := half hr'
    refine ⟨k,p,y,le_rfl,le_rfl,by omega,by simpa using Runs.nil y,by norm_num [ratio],
      by norm_num [ratio],dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _⟩
  have he : ratio (p-3) k = 27*ratio p k := by
    have h := ratio_append (p-3) k 3 0
    rw [Nat.sub_add_cancel (by omega : 3 ≤ p),Nat.add_zero] at h
    rw [h,show ratio 3 0 = 1/27 by norm_num [ratio]]
    ring
  obtain ⟨s,u,z,hs,hu,hus,w,h',ha,hd,_⟩ :=
    search (hy (by omega)) (by rw [he];linarith : 20 ≤ ratio (p-3) k) (by rw [he];linarith)
  rw [he,mul_assoc] at hd
  refine ⟨s,3+u,z,hs,by omega,by omega,?_⟩
  rw [← Nat.sub_sub]
  exact ⟨w,h',ha,hd⟩

theorem cover (hX : 0 ≤ X) (g : Gate n t X E) :
    ∃ s, s < min (n+1) (2*t+2) ∧ ∃ l, l < s+4 ∧
      ∃ f, f < 27*E+2 ∧ Event n t s l f X E := by
  obtain ⟨k,p,y,hk,hp,hr,hr',lo,hi,hy,hb⟩ := g
  obtain ⟨s,l,z,hs,hl,hl',w,⟨h₁,h₂⟩,ha,hd⟩ := branch hy hr hr'
  have he := ratio_append l s (p-l) (k-s)
  rw [Nat.add_sub_of_le hl,Nat.add_sub_of_le hs] at he
  have hu : ratio l s ≤ 2 :=
    (le_mul_of_one_le_right (ratio_pos l s).le h₁).trans (he.symm.trans_le hr')
  have hh := half hu
  have h₃ := Nat.floor_mono (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℚ) ≤ 27))
  have h₄ : ⌊27*(ratio p k*y)⌋₊ < ⌊27*X⌋₊+27*E+2 := by
    have h := Nat.floor_le (mul_nonneg (by norm_num : (0:ℚ) ≤ 27) (hX.trans lo))
    exact_mod_cast (show (⌊27*(ratio p k*y)⌋₊:ℚ) < ⌊27*X⌋₊+27*E+2 by
      linarith only [h,hi,Nat.lt_floor_add_one (27*X)])
  refine ⟨s,by omega,l,by omega,⌊27*(ratio p k*y)⌋₊-⌊27*X⌋₊,by omega,?_,z,?_,?_⟩
  · rwa [Nat.add_sub_of_le h₃]
  · obtain ⟨v,q⟩ := best_run (n-k) y
    have h := best_le (w.append q)
    rw [show k-s+(n-k) = n-s by omega] at h
    omega
  have hm : ratio (p-l) (k-s) = (3:ℚ)^l / 2^s * ratio p k := by
    rw [he,←mul_assoc,show (3:ℚ)^l / 2^s*ratio l s=1 by unfold ratio;field_simp,one_mul]
  have h₅ : (3:ℚ)^l / 2^s ≤ 60 :=
    (le_mul_of_one_le_right (by positivity) hr).trans (hm.symm.trans_le h₂)
  rw [hm,mul_assoc] at ha
  rw [mul_div_right_comm]
  rw [abs_le] at ha ⊢
  have hv := mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (3:ℚ)^l/2^s)
  have hv' := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (3:ℚ)^l/2^s)
  constructor <;> linarith only [ha.1,ha.2,hv,hv',
    mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℚ) E),Nat.cast_nonneg (α:=ℚ) E]

end Bounds.Rejoin
