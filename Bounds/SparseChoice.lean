import Bounds.SparsePackets
import Bounds.Rectangles

/-!
Refinement of the replacement argument. A terminal replacement has
an exact signed suffix offset v with 0 ≤ v ≤ 8. The new normalized
offset of the path is the old shadow d minus one term R*v.
-/

namespace Bounds.Sparse
open RelaxedCollatz

/-- A path with a certified decrease, operation count and expansion of
the offset relative to the actual endpoint y. -/
def Drop (x n s : ℕ) : Prop :=
  ∃ a b y, Runs x a b y ∧ a+b ≤ n ∧ 2001*y ≤ 2000*x ∧
    1 ≤ ratio a b ∧ ratio a b ≤ cap ∧ Expansion s cap n (ratio a b*y-x)

/-- A ready path is represented by its shadow offset, measured relative
to y+1 instead of y. -/
def Outcome (x n s : ℕ) (d : ℚ) : Prop :=
  Drop x n s ∨ (d ≤ 5/2 ∧ Ready x n d ∧ Expansion s cap n d)

theorem Drop.weaken {x n s n' s' : ℕ} (p : Drop x n s)
    (hn : n ≤ n') (hs : s ≤ s') : Drop x n' s' := by
  obtain ⟨a,b,y,h,cost,hy,hl,hu,exp⟩ := p
  exact ⟨a,b,y,h,cost.trans hn,hy,hl,hu,exp.weaken cap_pos hs hn⟩

theorem Outcome.weaken {x n s n' s' : ℕ} {d : ℚ} (p : Outcome x n s d)
    (hn : n ≤ n') (hs : s ≤ s') : Outcome x n' s' d := by
  rcases p with p | ⟨hd,⟨a,b,y,h,cost,h'⟩,exp⟩
  · exact .inl (p.weaken hn hs)
  · exact .inr ⟨hd,⟨a,b,y,h,cost.trans hn,h'⟩,exp.weaken cap_pos hs hn⟩

theorem finish {x n s a b y : ℕ} (hx : 50000 ≤ x) (p : Runs x a b y) (h : a+b ≤ n)
    (hr : 1001/1000 ≤ ratio a b) (hu : ratio a b ≤ cap)
    (he : ratio a b*y ≤ x+8+3*ratio a b) (exp : Expansion s cap n (ratio a b*y-x)) :
    Drop x n s := by
  refine ⟨a,b,y,p,h,?_,by linarith,hu,exp⟩
  have hx' : (50000:ℚ) ≤ x := by exact_mod_cast hx
  suffices (2001:ℚ)*y ≤ 2000*x by exact_mod_cast this
  by_cases hy : (y:ℚ) ≤ 3
  · linarith
  have hmul := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (le_of_not_ge hy))
  linarith

/-- Retain the integral correction v in the suffix lift. -/
theorem suffix {z m p q c v : ℕ}
    (hd : 2^q ∣ z+m) (hw : word p q c = true) (he : 3^p*m = 2^q*v+c) :
    ∃ y : ℕ, Runs z p q y ∧ ratio p q*(y+v) = (z:ℚ)+m := by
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
  have hy' : (y:ℚ)+v = 3^p*r := by exact_mod_cast (by omega : y+v = 3^p*r)
  rw [hy',hr',ratio]
  field_simp

/-- The lift from a rectangle, retaining its exact endpoint and offset.
At most nineteen extra halvings enter the gain from a normalized phase. -/
theorem lift {x i h k w : ℕ} {d : ℚ}
    (hx : 50000 ≤ x) (hi : 12 ≤ i) (hl : 1 ≤ ratio i h) (hu : ratio i h ≤ 2)
    (he : (x:ℚ)+d = ratio i h * 2^19 * w)
    (hc : Choice k (x%2^k) (ratio i h) d) :
    (∃ a b y v : ℕ, Runs x a b y ∧ a+b ≤ i+h+100 ∧
      1001/1000 ≤ ratio a b ∧ ratio a b ≤ cap ∧ (x:ℚ)+d = ratio a b*(y+v)) ∨
    (d ≤ 5/2 ∧ Ready x (i+h+100) d) := by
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
  have hh := ratio_counts hl
  rw [← ratio_append] at hf
  obtain ⟨z,p,hz⟩ := Accept.shift (by omega) (by omega) (by omega) rfl hm hw eq hf
  rcases ho with ⟨rfl,hd',hr⟩ | ⟨j,q,c,v,hj,hq,hword,hc,hr⟩
  · refine .inr ⟨hd',i+a,h+b,z,p,by omega,by omega,?_,?_⟩
    · rwa [ratio_append]
    · rwa [← hz,Nat.cast_add,Nat.cast_one] at eq
  · have hdiv : 2^q ∣ z+m := by
      rw [hz]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : q ≤ 19-b)) _
    obtain ⟨y,ps,hy⟩ := suffix hdiv hword hc
    refine .inl ⟨_,_,_,v,p.append ps,by omega,?_,?_,?_⟩
    · rwa [ratio_append,ratio_append i h]
    · rw [Nat.add_assoc,Nat.add_assoc h,ratio_append]
      exact (mul_le_mul_of_nonneg_right hu (ratio_pos _ _).le).trans (cap_short (by omega))
    · rw [ratio_append,mul_assoc,hy]
      rwa [← hz,Nat.cast_add] at eq

theorem replace (rule : ChoiceRule) {x i h w n s : ℕ} {d : ℚ}
    (hx : 50000 ≤ x) (hx4 : x%4 = 3) (hi : 12 ≤ i)
    (hl : 1 ≤ ratio i h) (hu : ratio i h ≤ 2) (hd : 1 ≤ d) (hd' : d ≤ 8)
    (he : (x:ℚ)+d = ratio i h * 2^19 * w)
    (hn : i+h+100 ≤ n) (exp : Expansion s cap n d) : Outcome x n (s+1) d := by
  obtain ⟨_,ch⟩ := rule x hx4 _ d hl hu hd hd'
  rcases lift hx hi hl hu he ch with ⟨a,b,y,v,p,cost,hr,hr',eq⟩ | ⟨hd'',ready⟩
  · have hv : v ≤ 256 := by
      suffices (v:ℚ) ≤ 256 by exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℚ) v),
        offset_nonneg p (by omega)]
    have hv' := mul_nonneg (ratio_pos a b).le (Nat.cast_nonneg (α:=ℚ) v)
    refine .inl (finish hx p (cost.trans hn) hr hr' (by linarith) ?_)
    rw [show ratio a b*y-x = d + -(ratio a b*v) by linarith]
    exact exp.add ((neg_term hv (by linarith) hr').mono le_rfl (cost.trans hn))
  · obtain ⟨a,b,y,p,cost,h'⟩ := ready
    exact .inr ⟨hd'',⟨a,b,y,p,cost.trans hn,h'⟩,exp.weaken cap_pos (by omega) le_rfl⟩

end Bounds.Sparse
