import Bounds.Backward

/-! The one-target restart test fails in only three classes.
Two consecutive failures, even after changing the up count, force
an exact division on the integer parts. -/
noncomputable section
namespace Bounds.Rejoin
open RelaxedCollatz Backward

variable {a b y : ℕ} {r r' : ℚ}

lemma double_bad (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : Bad (⌊r⌋₊ % 1024)) (h' : Bad (⌊r'⌋₊ % 1024))
    (he : 2*r' = r ∨ 2*r' = 3*r) :
    2*⌊r'⌋₊ = ⌊r⌋₊ ∨ 2*⌊r'⌋₊ = 3*⌊r⌋₊ := by
  have ha := Nat.floor_le hr
  have hb := Nat.floor_le hr'
  have hc := Nat.lt_floor_add_one r
  have hd := Nat.lt_floor_add_one r'
  unfold Bad at h h'
  rcases he with e|e
  · have h₁ : 2*⌊r'⌋₊ < ⌊r⌋₊+1 := by
      exact_mod_cast (show 2*(⌊r'⌋₊:ℚ) < ⌊r⌋₊+1 by linarith)
    have h₂ : ⌊r⌋₊ < 2*⌊r'⌋₊+2 := by
      exact_mod_cast (show (⌊r⌋₊:ℚ) < 2*⌊r'⌋₊+2 by linarith)
    omega
  have h₁ : 2*⌊r'⌋₊ < 3*⌊r⌋₊+3 := by
    exact_mod_cast (show 2*(⌊r'⌋₊:ℚ) < 3*⌊r⌋₊+3 by linarith)
  have h₂ : 3*⌊r⌋₊ < 2*⌊r'⌋₊+2 := by
    exact_mod_cast (show 3*(⌊r⌋₊:ℚ) < 2*⌊r'⌋₊+2 by linarith)
  omega

lemma propagate {s : ℕ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : Bad (⌊r⌋₊ % 1024)) (h' : 40 < s → Bad (⌊r'⌋₊ % 1024))
    (he : 2*r' = r ∨ 2*r' = 3*r)
    (hd : 2^s ∣ 2^42 * ⌊r'⌋₊) :
    2^(s+1) ∣ 2^42 * ⌊r⌋₊ := by
  by_cases hs : 40 < s
  · have hu := Nat.mul_dvd_mul_left 2 hd
    rw [←pow_succ',mul_left_comm] at hu
    rcases double_bad hr hr' h (h' hs) he with e|e
    · rwa [e] at hu
    rw [e,mul_left_comm] at hu
    exact (show Nat.Coprime (2^(s+1)) 3 from (by decide : Nat.Coprime 2 3).pow_left _).dvd_of_dvd_mul_left hu
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

/-- This repeats the identical Boolean checked for Bounds.restart.
It exposes the single-target branch of the verified finite test. -/
theorem checked : test 12 = true := by native_decide

lemma advance (hb : 40 < b) (hl : 20 ≤ ratio a b) (hh : ratio a b ≤ 60) :
    ∃ i, i ≤ a ∧ a ≤ i+1 ∧ 20 ≤ ratio i (b-1) ∧ ratio i (b-1) ≤ 60 ∧
    (2*ratio i (b-1) = ratio a b ∨ 2*ratio i (b-1) = 3*ratio a b) := by
  have e : 2*ratio a (b-1) = ratio a b := by
    nth_rw 2 [show b=b-1+1 by omega]
    unfold ratio
    rw [pow_succ]
    ring
  by_cases h : 40 ≤ ratio a b
  · exact ⟨a,le_rfl,by omega,by linarith,by linarith,Or.inl e⟩
  have ha : 0 < a := by
    by_contra! h₁
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 6 ≤ b by omega)
    rw [ratio,show a=0 by omega,pow_zero,div_one] at hh
    linarith
  have g : ratio (a-1) (b-1) = 3*ratio a (b-1) := by
    nth_rw 2 [show a=a-1+1 by omega]
    unfold ratio
    rw [pow_succ]
    field_simp
  exact ⟨a-1,by omega,by omega,by linarith,by linarith,Or.inr (by linarith)⟩

theorem search (hy : y%3 ≠ 0) (hl : 20 ≤ ratio a b) (hh : ratio a b ≤ 60) :
    ∃ s u z, s ≤ b ∧ u ≤ a ∧ u ≤ s ∧
      Runs z (a-u) (b-s) y ∧ (1 ≤ ratio (a-u) (b-s) ∧ ratio (a-u) (b-s) ≤ 60) ∧
      |(z:ℚ)-ratio (a-u) (b-s)*y| ≤ 15 ∧
      2^s ∣ 2^42 * ⌊ratio a b*y⌋₊ ∧
      (40 < s → Bad (⌊ratio a b*y⌋₊ % 1024)) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    have ha : a ≤ b := by
      have h₁ : (1:ℚ) ≤ ratio a b := by linarith
      rw [ratio,le_div_iff₀ (by positivity),one_mul] at h₁
      exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp
        ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℚ)≤3) _).trans h₁)
    by_cases hb : 40 < b
    · by_cases h : Bad (⌊ratio a b*y⌋₊ % 1024)
      · obtain ⟨i,hi,hi',hr,hr',he⟩ := advance hb hl hh
        obtain ⟨s,u,z,hs,hu,hus,p,hp,hz,hd,hbad⟩ := ih (b-1) (by omega) hr hr'
        refine ⟨s+1,a-i+u,z,by omega,by omega,by omega,?_⟩
        rw [show a-(a-i+u) = i-u by omega, show b-(s+1) = b-1-s by omega]
        exact ⟨p,hp,hz,propagate (mul_nonneg (ratio_pos ..).le (by positivity))
          (mul_nonneg (ratio_pos ..).le (by positivity)) h hbad
          (by rw [←mul_assoc];rcases he with e|e
              · exact Or.inl (by rw [e])
              · exact Or.inr (by rw [e,mul_assoc])) hd,fun _ => h⟩
      have ha' : 14 ≤ a := by
        by_contra! e
        have h₁ := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3) e.le
        have h₂ := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb.le
        rw [ratio,div_le_iff₀ (by positivity)] at hh
        linarith
      obtain ⟨k,hk,p⟩ := one_target checked ha' (by omega) hy hl h
      refine ⟨0,0,_,by omega,by omega,by omega,p,⟨by simpa using (show 1 ≤ ratio a b by linarith),hh⟩,?_,one_dvd _,by omega⟩
      have lo := Nat.floor_le (mul_nonneg (ratio_pos a b).le (Nat.cast_nonneg (α:=ℚ) y))
      have hi := Nat.lt_floor_add_one (ratio a b*y)
      simp only [Nat.sub_zero]
      rw [abs_le]
      constructor
      · have hu : (⌊ratio a b*y⌋₊:ℚ) ≤ ↑(⌊ratio a b*y⌋₊-k : ℕ)+14 := by
          exact_mod_cast (show ⌊ratio a b*y⌋₊ ≤ ⌊ratio a b*y⌋₊-k+14 by omega)
        linarith
      have hu := Nat.cast_le (α:=ℚ) |>.mpr (Nat.sub_le ⌊ratio a b*y⌋₊ k)
      linarith
    refine ⟨b,a,y,le_rfl,le_rfl,ha,?_,?_,?_,dvd_mul_of_dvd_left
      (pow_dvd_pow _ (by omega)) _,by omega⟩
    · simpa using Runs.nil y
    · norm_num [ratio]
    · norm_num [ratio]

end Bounds.Rejoin
