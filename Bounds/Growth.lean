import Bounds.Rules

/-! Extremal growth with a prescribed number of U operations. -/

namespace Bounds
open RelaxedCollatz

theorem product_bounds {x a b y : ℕ} (p : Runs x a b y) (hx : 0 < x) :
    3^a*x ≤ 2^b*y ∧ 2^b*y ≤ 4^a*x := by
  induction p with
  | nil => simp
  | @up x y a b _ ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    rw [pow_succ,pow_succ 4,Nat.mul_assoc,Nat.mul_assoc]
    exact ⟨(Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans h₁,
      h₂.trans (Nat.mul_le_mul_left _ (by omega))⟩
  | @down x y a b _ ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    rw [pow_succ' 2,Nat.mul_assoc,Nat.mul_left_comm (3^a),Nat.mul_left_comm (4^a)]
    exact ⟨Nat.mul_le_mul_left 2 h₁,Nat.mul_le_mul_left 2 h₂⟩

theorem all_ups (x a : ℕ) : ∃ y, Runs x a 0 y := by
  induction a generalizing x with
  | zero => exact ⟨x,.nil x⟩
  | succ a ih =>
    obtain ⟨y,p⟩ := ih (3*x+1)
    exact ⟨y,.up p⟩

theorem prod_cap (x q : ℕ) (hx : 0 < x) :
    ∃ H : ℕ, ∀ b y, Runs x q b y → 2^b*y ≤ H :=
  ⟨4^q*x,fun _ _ p => (product_bounds p hx).2⟩

open scoped Classical

/-- Largest attainable 2^b y for positive x with exactly q up steps.
The extension at zero is irrelevant. -/
noncomputable def G (x q : ℕ) :=
  if hx : 0 < x then Nat.find (prod_cap x q hx) else 0

theorem le_G {x q b y : ℕ} (hx : 0 < x) (p : Runs x q b y) :
    2^b*y ≤ G x q := by
  rw [G,dif_pos hx]
  exact Nat.find_spec (prod_cap x q hx) b y p

theorem G_ge {x : ℕ} (hx : 0 < x) (q : ℕ) : 3^q*x ≤ G x q := by
  obtain ⟨y,p⟩ := all_ups x q
  exact (product_bounds p hx).1.trans (le_G hx p)

theorem G_attained {x : ℕ} (hx : 0 < x) (q : ℕ) :
    ∃ b y, Runs x q b y ∧ G x q = 2^b*y := by
  have hg : 0 < G x q := lt_of_lt_of_le (by positivity) (G_ge hx q)
  by_contra! h
  have hm : ∀ b y, Runs x q b y → 2^b*y ≤ G x q - 1 := by
    intro b y p
    have h1 := le_G hx p
    have h2 := h b y p
    omega
  have bad := Nat.find_min' (prod_cap x q hx) hm
  rw [G,dif_pos hx] at bad hg
  omega

theorem has_growth (q : ℕ) : ∃ r : ℕ, ∃ x : ℕ, 0 < x ∧ G x q = r :=
  ⟨G 1 q,1,by decide,rfl⟩

/-- The smallest maximum over all positive inputs. -/
noncomputable def m (q : ℕ) := Nat.find (has_growth q)

theorem m_attained (q : ℕ) : ∃ x : ℕ, 0 < x ∧ G x q = m q :=
  Nat.find_spec (has_growth q)

theorem m_le_G {x : ℕ} (hx : 0 < x) (q : ℕ) : m q ≤ G x q :=
  Nat.find_min' (has_growth q) ⟨x,hx,rfl⟩

/-- The peak ratio along a route controls all accumulated offsets.
Only the final route and the peak prefix are needed in the conclusion. -/
theorem peak {x a b y : ℕ} (p : Runs x a b y) :
    ∃ i j z, Runs x i j z ∧ i ≤ a ∧ j ≤ b ∧ 1 ≤ ratio i j ∧
      ratio a b * y ≤ x + a * ratio i j / 3 ∧
      ratio i j * z ≤ x + i * ratio i j / 3 := by
  induction p with
  | nil x => exact ⟨0,0,x,.nil x,by norm_num [ratio]⟩
  | @up x y a b _ ih =>
    obtain ⟨i,j,z,h,hi,hj,hr,he,hz⟩ := ih
    have ha : ratio (a+1) b = ratio a b / 3 := by
      rw [ratio,ratio,pow_succ]
      field_simp
    push_cast at he hz
    by_cases h3 : 3 ≤ ratio i j
    · have hi' : ratio (i+1) j = ratio i j / 3 := by
        rw [ratio,ratio,pow_succ]
        field_simp
      refine ⟨i+1,j,z,.up h,by omega,hj,?_,?_,?_⟩ <;>
        rw [hi'] <;> try rw [ha]
      all_goals push_cast; linarith
    · refine ⟨0,0,x,.nil x,by omega,by omega,by norm_num [ratio],?_,by simp [ratio]⟩
      rw [ha,show ratio 0 0 = 1 by norm_num [ratio]]
      push_cast
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h3) (Nat.cast_nonneg (α:=ℚ) a)]
  | @down x y a b _ ih =>
    obtain ⟨i,j,z,h,hi,hj,hr,he,hz⟩ := ih
    have hb : ratio a (b+1) = 2 * ratio a b := by
      rw [ratio,ratio,pow_succ']
      ring
    have hj' : ratio i (j+1) = 2 * ratio i j := by
      rw [ratio,ratio,pow_succ']
      ring
    refine ⟨i,j+1,z,.down h,hi,by omega,?_,?_,?_⟩ <;>
      rw [hj'] <;> try rw [hb]
    all_goals push_cast; linarith

end Bounds
