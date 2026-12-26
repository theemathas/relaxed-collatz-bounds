import Bounds.SparseSignedRun
import Bounds.SparsePackets

/-!
Use an ordinary integral surrogate X satisfying x = c X + p^T q.
The necessary precision T will depend on x, never on X. Bounded
displacements control the valuations that could otherwise make an
ordinary surrogate path too long to translate back.
-/

namespace Bounds.Signed
open RelaxedCollatz

def Lift (p : ℕ) (c : ℤ) (x X T : ℕ) : Prop := ∃ q : ℤ, (x:ℤ) = c*X + p^T*q

variable {c : ℤ} {x y X Y T p a b : ℕ}

theorem binary (hc : c.natAbs.Coprime 6) (x M T : ℕ) :
    ∃ X : ℕ, M ≤ X ∧ Lift 2 c x X T := by
  obtain ⟨X,hX,_,q,hq⟩ := liftBits hc (x:=x) (X:=M) (s:=0) (t:=x-c*M)
    (by simp) (Nat.zero_le T)
  exact ⟨X,hX,q,hq⟩

theorem unitC (hc : c.natAbs.Coprime 6) : c%3 ≠ 0 := by
  have h := Nat.prime_three.coprime_iff_not_dvd.mp
    (hc.of_dvd_right (by decide : 3 ∣ 6)).symm
  omega

theorem ternary (hc : c.natAbs.Coprime 6) (y M T : ℕ) :
    ∃ Y : ℕ, M ≤ Y ∧ Lift 3 c y Y T := by
  induction T with
  | zero => exact ⟨M,le_rfl,y-c*M,by simp⟩
  | succ T ih =>
    obtain ⟨Y,hY,q,hq⟩ := ih
    have hc' := unitC hc
    have ex : ∃ r : ℕ, ∃ t : ℤ, q = c*r+3*t := by
      by_cases h : q%3 = 0
      · exact ⟨0,q/3,by omega⟩
      rcases (by omega : q%3 = 1 ∨ q%3 = 2) with hq|hq <;>
          rcases (by omega : c%3 = 1 ∨ c%3 = 2) with hr|hr
      · exact ⟨1,q/3-c/3,by omega⟩
      · exact ⟨2,q/3-2*(c/3)-1,by omega⟩
      · exact ⟨2,q/3-2*(c/3),by omega⟩
      · exact ⟨1,q/3-c/3,by omega⟩
    obtain ⟨r,t,ht⟩ := ex
    refine ⟨Y+3^T*r,by omega,t,?_⟩
    rw [hq,ht,pow_succ]
    push_cast
    ring

theorem Lift.unit (h : Lift 3 c y Y T) (ht : 0 < T) (hy : y%3 ≠ 0) : Y%3 ≠ 0 := by
  obtain ⟨q,hq⟩ := h
  intro hd
  have h' : (3:ℤ) ∣ Y := by omega
  have : (3:ℤ) ∣ y := by
    rw [hq]
    exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_left (dvd_pow_self 3 ht.ne') _)
  omega

/-- Either prime can be used here. A large p-power dividing u(X+d)
would make the positive real number u(x+cd) a multiple of a larger
integer, since p^T divides x-cX. -/
theorem Lift.valuation (h : Lift p c x X T) (hp : 2 ≤ p)
    (hx : 0 < x) (hc : 10*c.natAbs ≤ x)
    {u n k w : ℕ} {d : ℚ} (hu : 0 < u) (hun : u ≤ 2^n)
    (hd : |d| ≤ 5) (he : (u:ℚ)*(X+d) = p^k*w)
    (ht : n+Nat.log 2 x+2 ≤ T) : k ≤ n+Nat.log 2 x+1 := by
  let N := n+Nat.log 2 x+2
  have hx' : (0:ℚ) < x := by exact_mod_cast hx
  have hc' : (10:ℚ)*c.natAbs ≤ x := by exact_mod_cast hc
  have habs : |(c:ℚ)*d| ≤ (c.natAbs:ℚ)*5 := by
    rw [abs_mul,← Int.cast_abs,← Nat.cast_natAbs]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  obtain ⟨h₁,h₂⟩ := abs_le.mp habs
  have low : 0 < (u:ℚ)*(x+c*d) := mul_pos (by positivity) (by linarith)
  have high : (u:ℚ)*(x+c*d) < p^N := by
    have h1 : (u:ℚ) ≤ 2^n := by exact_mod_cast hun
    have h2 : (x:ℚ) < 2^(Nat.log 2 x+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) x
    have h3 : (2:ℚ)^N ≤ p^N := by exact_mod_cast Nat.pow_le_pow_left hp N
    apply lt_of_lt_of_le _ h3
    rw [show N = n+((Nat.log 2 x).succ+1) by unfold N; omega,pow_add,pow_succ]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℚ) ≤ x+c*d))
      (mul_lt_mul_of_pos_left (by linarith) (by positivity))
  by_contra! bad
  obtain ⟨q,hq⟩ := h
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show N ≤ T from ht)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show N ≤ k by unfold N; omega)
  let z : ℤ := c*(p:ℤ)^j*w + u*(p:ℤ)^i*q
  have eq : (u:ℚ)*(x+c*d) = p^N*z := by
    have hq' : (x:ℚ) = c*X+(p:ℚ)^T*q := by exact_mod_cast hq
    rw [hq',hi,pow_add]
    rw [hj,pow_add] at he
    unfold z
    push_cast
    linear_combination (c:ℚ)*he
  rw [eq] at low high
  have hz : (0:ℚ) < z := pos_of_mul_pos_right low (by positivity)
  have hz' : (1:ℚ) ≤ z := by
    have hz'' : 0 < z := by exact_mod_cast hz
    exact_mod_cast (by omega : 1 ≤ z)
  exact high.not_ge (le_mul_of_one_le_right (by positivity) hz')

theorem translation_eq {u v t : ℤ} (hX : u = c*X+2^b*t) (hY : v = c*Y+3^a*t) :
    ratio a b*v-u = c*(ratio a b*Y-X) := by
  rw [hX,hY]
  unfold ratio
  push_cast
  field_simp
  ring

theorem Lift.source (h : Lift 2 c x X T) (hx : 0 < x)
    (p : Runs X a b Y) (hb : b ≤ T) :
    ∃ z : ℤ, ratio a b*z-x = c*(ratio a b*Y-X) ∧
      (0 < z → Counted c x a b z) := by
  obtain ⟨q,hq⟩ := h
  let t := (2:ℤ)^(T-b)*q
  have hX : (x:ℤ) = c*X+2^b*t := by
    unfold t
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hb]
    exact hq
  let z := c*Y+3^a*t
  exact ⟨z,by simpa using translation_eq (a:=a) (v:=z) (Y:=Y) hX rfl,
    fun hz => Counted.translate p (by omega) hz hX rfl⟩

private theorem unit_mul {z : ℤ} (hz : z%3 ≠ 0) (hX : X%3 ≠ 0) :
    (z*X)%3 ≠ 0 := by
  rw [Int.mul_emod]
  rcases (by omega : z%3 = 1 ∨ z%3 = 2) with h|h <;>
    rcases (by omega : (X:ℤ)%3 = 1 ∨ (X:ℤ)%3 = 2) with k|k <;>
      rw [h,k] <;> decide

theorem Lift.target (h : Lift 3 c y Y T) (hy : 0 < y)
    (hc : c.natAbs.Coprime 6) (p : Runs X a b Y) (hX : X%3 ≠ 0) (ha : a < T) :
    ∃ z : ℤ, z%3 ≠ 0 ∧ ratio a b*y-z = c*(ratio a b*Y-X) ∧
      (0 < z → Counted c z a b y) := by
  obtain ⟨q,hq⟩ := h
  let t := (3:ℤ)^(T-a)*q
  have hY : (y:ℤ) = c*Y+3^a*t := by
    unfold t
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ha.le]
    exact hq
  let z := c*X+2^b*t
  refine ⟨z,?_,by simpa using translation_eq (b:=b) (u:=z) (X:=X) rfl hY,
    fun hz => Counted.translate p hz (by omega) rfl hY⟩
  have hu := unit_mul (unitC hc) hX
  have ht : 3 ∣ 2^b*t :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : T-a ≠ 0)) _) _
  unfold z
  omega

end Bounds.Signed
