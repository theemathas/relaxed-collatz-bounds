import Bounds.Front

/-! Finite loop verification. Small exact offsets suffice through 15
halvings. For k ≥ 16 a phase interval check handles the full range. -/

namespace Bounds
open RelaxedCollatz

def smallLoops : Bool :=
  (List.range 16).all fun k =>
    (List.range (k+1)).any fun a =>
      2^k ≤ 3^a && word a k (3^a-2^k) && (26/1000:ℚ) ≤ ratio a k

/-- The right endpoint of the phase interval in thousandths, then the
increment j of the up count and a prefix. The left endpoints chain. -/
def pieces : List (ℕ × ℕ × Front) :=
  [(1085,1,⟨7,8,1163⟩), (1160,1,⟨5,4,131⟩), (1270,2,⟨3,2,19⟩),
   (1330,1,⟨6,5,377⟩), (1380,2,⟨8,8,5281⟩), (1425,1,⟨3,0,13⟩),
   (1442,1,⟨5,1,125⟩), (1540,2,⟨7,6,1739⟩), (1620,2,⟨9,9,15587⟩),
   (1850,2,⟨2,1,5⟩), (2170,2,⟨8,9,4513⟩), (2300,2,⟨6,5,505⟩),
   (2440,2,⟨8,8,4513⟩), (2800,2,⟨1,0,1⟩), (3000,2,⟨7,8,1163⟩)]

def coverLoops (l : ℚ) : List (ℕ × ℕ × Front) → Bool
  | [] => decide (3 ≤ l)
  | (r,j,f)::tail =>
    let h : ℚ := r/1000
    1 ≤ j && j ≤ 2 &&
      f.check 16 65535 9 9 (l/3^j) (1-h/3^j) (1-l/3^j) && coverLoops h tail

def loopsOK := smallLoops && coverLoops 1 pieces

theorem coverLoops_sound {l u : ℚ} {ps : List (ℕ × ℕ × Front)}
    (hl : l ≤ u) (hu : u < 3) (hc : coverLoops l ps = true) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 ∧ Accept 16 65535 9 9 (u/3^j) (1-u/3^j) := by
  induction ps generalizing l with
  | nil =>
    simp only [coverLoops,decide_eq_true_eq] at hc
    linarith
  | cons z zs ih =>
    rcases z with ⟨r,j,f⟩
    simp only [coverLoops,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hj,hj'⟩,hf⟩,ht⟩ := hc
    by_cases h : u ≤ (r:ℚ)/1000
    · have hlo := div_le_div_of_nonneg_right hl (show (0:ℚ) ≤ 3^j by positivity)
      have hhi := div_le_div_of_nonneg_right h (show (0:ℚ) ≤ 3^j by positivity)
      exact ⟨j,hj,hj',Front.check_sound hf hlo (by linarith) (by linarith)⟩
    · exact ih (by linarith : (r:ℚ)/1000 ≤ u) ht

theorem split_two (n : ℕ) (h : 0 < n) :
    ∃ k t : ℕ, n = 2^k*t ∧ t%2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n%2 = 0
    · obtain ⟨k,t,ht,ho⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨k+1,t,?_,ho⟩
      rw [pow_succ',Nat.mul_assoc,← ht]
      omega
    · exact ⟨0,n,by simp,by omega⟩

/-- Return to the translated class of -1 with k down steps. -/
def Loop (y k t : ℕ) : Prop :=
  ∃ a z, Runs y a k z ∧ a ≤ k+2 ∧ 26/1000 ≤ ratio a k ∧ z+1 = 3^a*t

theorem smallLoops_sound (hc : smallLoops = true)
    {y k t : ℕ} (ht : y+1 = 2^k*t) (hk : k < 16) : Loop y k t := by
  have h := List.all_eq_true.mp hc k (List.mem_range.mpr hk)
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,ha,⟨hle,hw⟩,hr⟩ := h
  have hz : 0 < 3^a*t := by
    have hp : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < 2^k*t)
    positivity
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  refine ⟨a,z,word_sound hw ?_,by omega,hr,hz.symm⟩
  have hu : 3^a*(y+1) = 2^k*(z+1) := by
    rw [ht,Nat.mul_left_comm,hz]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one] at hu
  omega

theorem largeLoops_sound (hc : coverLoops 1 pieces = true)
    {y k t : ℕ} (hy : 0 < y) (ht : y+1 = 2^k*t) (hk : 16 ≤ k) : Loop y k t := by
  let a := Nat.log 3 (2^k)
  have ha : 10 ≤ a := Nat.le_log_of_pow_le (by decide) (by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega)
  have ha' : a ≤ k := by
    have h := Nat.log_anti_left (n:=2^k) (by decide : 1 < 2) (by decide : 2 ≤ 3)
    rw [Nat.log_pow (by decide)] at h
    exact h
  have hl : 1 ≤ ratio a k := by
    rw [ratio,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.pow_log_le_self 3 (show (2:ℕ)^k ≠ 0 by positivity)
  have hu : ratio a k < 3 := by
    rw [ratio,div_lt_iff₀ (by positivity),← pow_succ']
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^k)
  obtain ⟨j,hj,hj',hf⟩ := coverLoops_sound hl hu hc
  have hr : ratio a k / 3^j = ratio (a+j) k := by
    rw [ratio,ratio,pow_add]
    field_simp
  have hgain : 26/1000 ≤ ratio (a+j) k := by
    rw [← hr,le_div_iff₀ (by positivity)]
    have h : (3:ℚ)^j ≤ 3^2 := pow_le_pow_right₀ (by norm_num) hj'
    linarith
  have hmod : y % 2^16 = 65535 := by
    have hd : 2^16 ∣ y+1 := ht ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) t
    have h := Nat.mod_eq_zero_of_dvd hd
    omega
  have hw : (3^(a+j)*t)%3 = 0 := by
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) t)
  have he : (y:ℚ)+1 = ratio (a+j) k * (3^(a+j)*t:ℕ) := by
    have ht' : (y:ℚ)+1 = 2^k*t := by exact_mod_cast ht
    rw [ht',ratio]
    push_cast
    field_simp
  rw [hr] at hf
  obtain ⟨z,p,hz⟩ := Accept.shift (a:=a+j) (b:=k) (A:=9) (B:=9) (m:=1)
    (by omega) (by omega) hy hmod (by decide) hw he (by simpa using hf)
  exact ⟨a+j,z,p,by omega,hgain,hz⟩

theorem loop_of_check (hc : loopsOK = true) : LoopRule := by
  obtain ⟨hs,hl⟩ := Bool.and_eq_true_iff.mp hc
  intro y hy
  obtain ⟨k,t,ht,ho⟩ := split_two (y+1) (by omega)
  have h : Loop y k t := by
    rcases lt_or_ge k 16 with hk|hk
    · exact smallLoops_sound hs ht hk
    · exact largeLoops_sound hl hy ht hk
  obtain ⟨a,z,p,ha,hr,hz⟩ := h
  have hp : 2^k ≤ y+1 := by
    rw [ht]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hb := Nat.le_log_of_pow_le (by decide : 1<2) hp
  have he : z%2 = 0 := by
    have hh : (3^a*t)%2 = 1 := by rw [Nat.mul_mod,three_pow_odd,ho]
    omega
  have hd := Runs.down (Runs.nil (z/2))
  rw [show 2*(z/2) = z by omega] at hd
  refine ⟨a,k+1,z/2,p.append hd,by omega,?_,?_⟩
  · have hs : ratio a (k+1) = 2 * ratio a k := by
      unfold ratio
      rw [pow_succ']
      ring
    linarith
  · have ht' : (y:ℚ)+1 = 2^k*t := by exact_mod_cast ht
    have hz' : (2:ℚ)*(z/2:ℕ)+1 = 3^a*t := by
      exact_mod_cast (show 2*(z/2)+1 = 3^a*t by omega)
    rw [ht',ratio,pow_succ]
    field_simp
    linear_combination -hz'

/-- The small loop table and fifteen phase intervals. -/
theorem loops_verified : loopsOK = true := by native_decide

theorem loopRule : LoopRule := loop_of_check loops_verified

end Bounds
