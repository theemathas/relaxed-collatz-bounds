import Bounds.Front

/-! Sound lifting of a replacement from a finite rectangle certificate. -/

namespace Bounds
open RelaxedCollatz

/-- The finite alternative at a single residue, phase and offset. The
suffix witness represents a walk on negative integers algebraically. -/
def Choice (k u : ℕ) (t d : ℚ) : Prop :=
  ∃ a b m : ℕ, 1 ≤ a ∧ a ≤ 24 ∧ b ≤ 19 ∧ m%3 ≠ 0 ∧
    let R := t * ratio a b
    Accept k u 11 7 R (d-R*m) ∧
    ((m = 1 ∧ d ≤ 5/2 ∧ 151/1000 ≤ R) ∨
      ∃ p q c v : ℕ, p ≤ 10 ∧ b+q ≤ 19 ∧ word p q c = true ∧
        3^p*m = 2^q*v + c ∧ 1001/1000 ≤ R * ratio p q)

/-- A signed suffix can be used at z when z+m supplies the required
halvings. Its output is bounded without any assumptions on signs of
intermediate rational iterates. -/
theorem lift_suffix {z m p q c v : ℕ}
    (hd : 2^q ∣ z+m) (hw : word p q c = true) (he : 3^p*m = 2^q*v+c) :
    ∃ y : ℕ, Runs z p q y ∧ ratio p q*y ≤ (z:ℚ)+m := by
  obtain ⟨r,hr⟩ := hd
  have haux : 3^p*z + c + 2^q*v = 2^q*(3^p*r) := by
    rw [Nat.add_assoc, Nat.add_comm c, ← he, ← Nat.mul_add, hr, Nat.mul_left_comm]
  have hle : v ≤ 3^p*r := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^q)
    omega
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hle
  rw [hy,Nat.mul_add] at haux
  refine ⟨y,word_sound hw (by omega),?_⟩
  have hr' : (z:ℚ)+m = 2^q*r := by exact_mod_cast hr
  have hy' : (3:ℚ)^p*r = v+y := by exact_mod_cast hy
  have h : (y:ℚ) ≤ 3^p*r := by linarith [Nat.cast_nonneg (α:=ℚ) v]
  rw [hr',ratio]
  field_simp
  linarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ 2^q)]

theorem Choice.lift {x i h k w : ℕ} {d : ℚ}
    (hx : 50000 ≤ x) (hi : 12 ≤ i) (hl : 1 ≤ ratio i h)
    (hd : d ≤ 8) (he : (x:ℚ)+d = ratio i h * 2^19 * w)
    (hc : Choice k (x%2^k) (ratio i h) d) :
    ∃ a b y, Runs x a b y ∧ a+b ≤ i+h+100 ∧ b ≤ h+19 ∧
      ((1001/1000 ≤ ratio a b ∧ ratio a b * y ≤ x+8+3*ratio a b) ∨
       (d ≤ 5/2 ∧ 12 ≤ a ∧ 151/1000 ≤ ratio a b ∧ (x:ℚ)+d = ratio a b * (y+1))) := by
  obtain ⟨a,b,m,ha,ha',hb,hm,hf,ho⟩ := hc
  let W := 2^(19-b)*(3^a*w)
  have hw : W%3 = 0 :=
    Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) w) _)
  have eq : (x:ℚ)+d = ratio (i+a) (h+b) * W := by
    rw [he,ratio_append,mul_assoc,mul_assoc]
    congr 1
    unfold W ratio
    push_cast
    have hv : (2:ℚ)^b * 2^(19-b) = 2^19 := by
      rw [← pow_add,Nat.add_sub_of_le hb]
    field_simp
    linear_combination -(w:ℚ) * hv
  have hh : 7 ≤ h := by
    rw [ratio,le_div_iff₀ (by positivity),one_mul] at hl
    have h1 : 3^i ≤ 2^h := by exact_mod_cast hl
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 3) hi
    by_contra! h3
    have h4 := Nat.pow_lt_pow_right (by decide : 1 < 2) h3
    omega
  rw [← ratio_append] at hf
  obtain ⟨z,p,hz⟩ := Accept.shift (by omega) (by omega) (by omega) rfl hm hw eq hf
  rcases ho with ⟨rfl,hd',hr⟩ | ⟨j,q,c,v,hj,hq,hword,hc,hr⟩
  · refine ⟨i+a,h+b,z,p,by omega,by omega,.inr ⟨hd',by omega,?_,?_⟩⟩
    · rwa [ratio_append]
    · rwa [← hz,Nat.cast_add,Nat.cast_one] at eq
  · have hdiv : 2^q ∣ z+m := by
      rw [hz]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : q ≤ 19-b)) _
    obtain ⟨y,ps,hy⟩ := lift_suffix hdiv hword hc
    refine ⟨_,_,_,p.append ps,by omega,by omega,.inl ⟨?_,?_⟩⟩
    · rwa [ratio_append,ratio_append i h]
    · have hs := ratio_pos (i+a) (h+b)
      have hle := mul_le_mul_of_nonneg_left hy hs.le
      rw [← hz,Nat.cast_add] at eq
      rw [ratio_append]
      have hp := ratio_pos j q
      linarith [mul_pos hs hp]

theorem Choice.sound {x i h k w : ℕ} {d : ℚ}
    (hx : 50000 ≤ x) (hi : 12 ≤ i) (hl : 1 ≤ ratio i h)
    (hd : d ≤ 8) (he : (x:ℚ)+d = ratio i h * 2^19 * w)
    (hc : Choice k (x%2^k) (ratio i h) d) : Outcome x (i+h+100) d := by
  obtain ⟨a,b,y,p,cost,_,h⟩ := hc.lift hx hi hl hd he
  rcases h with ⟨hr,hg⟩|⟨hd',hr⟩
  · exact .inl (finish hx p cost hr hg)
  · exact .inr ⟨hd',a,b,y,p,cost,hr⟩

end Bounds
