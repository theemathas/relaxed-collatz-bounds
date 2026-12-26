import Bounds.LadderPolynomial

/-!
# Integer parameter choices

Here L is the bit length parameter, s is a desired saving and h
measures the accuracy of a rational ratio r close to 1. The sample
length is proportional to L/h. The necessary modulus exponent is
only a constant times L/s.
-/

namespace Bounds.Ladder

/-- Number of points of a sampled geometric progression. -/
def span (L h : ℕ) := 32 * (L/h)

/-- Bit precision required on exactly divisible parts of samples. -/
def gap (L s : ℕ) := 10000 * (L/s)

/-- Allowed error exponent on the small real shifts. -/
def tolerance (L s : ℕ) := 100 * (L/s)

theorem div_half {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    a ≤ 2 * (b*(a/b)) := by
  have hz : 1 ≤ a/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using h)
  have hs : b ≤ b*(a/b) := Nat.le_mul_of_pos_right _ hz
  have hq := Nat.div_add_mod a b
  have hr := Nat.mod_lt a hb
  omega

theorem scale_coarse {s L : ℕ} (hs : 1000000 ≤ s) (hL : s ≤ L) :
    0 < L/s ∧ 1000000*(L/s) ≤ L := by
  constructor
  · exact (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by simpa using hL)
  · exact (Nat.mul_le_mul_right _ hs).trans (Nat.mul_div_le L s)

theorem span_estimate {s h L n : ℕ} (hs : 1000000 ≤ s) (h₁ : s^2 ≤ h)
    (h₂ : h ≤ L/s) (hn : n = span L h) :
    s ≤ n ∧ 16*L ≤ h*n ∧ h*n ≤ 32*L ∧ s*n ≤ 64*(L/s) := by
  have hs1 : s ≤ h := (Nat.le_self_pow (by decide : 2 ≠ 0) s).trans h₁
  have hpos : 0 < s := by omega
  have hsL : h*s ≤ L := (Nat.le_div_iff_mul_le hpos).mp h₂
  have hs' : s ≤ L/h := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
  have hL : h ≤ L := (Nat.le_mul_of_pos_right h hpos).trans hsL
  unfold span at hn
  have htop : h*n ≤ 32*L := by
    rw [hn, mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le L h)
  refine ⟨by omega,?_,htop,?_⟩
  · rw [hn, mul_left_comm]
    have := div_half (by omega) hL
    omega
  · apply le_of_mul_le_mul_left _ hpos
    calc
      _ = s^2 * n := by ring
      _ ≤ h*n := Nat.mul_le_mul_right n h₁
      _ ≤ 32*L := htop
      _ ≤ 64*(s*(L/s)) := by have := div_half hpos (hs1.trans hL); omega
      _ = _ := by ring

/-- With n points, even half the points satisfying the same
near-multiple condition is impossible. -/
theorem no_grid {s h L n : ℕ} {U : Finset ℕ} {r T : ℚ}
    (hs : 1000000 ≤ s) (h₁ : s^2 ≤ h) (h₂ : h ≤ L/s)
    (hn : n = span L h) (hU : U ⊆ Finset.range n) (hd : n ≤ 2*U.card)
    (hr : 1 < r) (hr' : 2^h * (r-1) ≤ 1) (hl : 1 ≤ 2^(h+2) * ((r-1)/r))
    (hT : |T| ≤ 2^(2*L)) (hT' : 2^(L/2) ≤ T)
    (hg : ∀ i ∈ U, Near (gap L s) (tolerance L s) (T * r^i)) :
    False := by
  obtain ⟨hsn,hn₁,hn₂,hn₃⟩ := span_estimate hs h₁ h₂ hn
  have hp : 0 < s := by omega
  have hL : s ≤ L := (Nat.le_self_pow (by decide : 2 ≠ 0) s).trans
    (h₁.trans (h₂.trans (Nat.div_le_self _ _)))
  obtain ⟨hR,hR'⟩ := scale_coarse hs hL
  have hn₄ : n ≤ 64*(L/s) := (Nat.le_mul_of_pos_left _ hp).trans hn₃
  let e := n/s
  let m := U.card-e
  let P := 8*(s*n)
  have he₁ : s*e ≤ n := Nat.mul_div_le _ _
  have he₂ : n ≤ 2*(s*e) := div_half hp hsn
  have he₃ : 4*e ≤ n := (Nat.mul_le_mul_right _ (by omega : 4 ≤ s)).trans he₁
  have hc : U.card ≤ n := (Finset.card_le_card hU).trans (Finset.card_range _).le
  have hem : U.card = m+e := by unfold m; omega
  have hm : 4*L ≤ h*m := by
    have hm₁ : n ≤ 4*m := by omega
    have hm₂ : h*n ≤ 4*(h*m) := by
      rw [mul_left_comm 4 h]
      exact Nat.mul_le_mul_left _ hm₁
    omega
  have hsize : (P+2*n)*m < P*U.card := by
    have pa : n*(2*n) ≤ 4*n*(s*e) := by
      have hnm := Nat.mul_le_mul_left n he₂
      have hnm' := Nat.mul_le_mul_left 2 hnm
      convert hnm' using 1 <;> ring
    have p₁ : 2*n*m < P*e := by
      have pb : 2*n*m ≤ n*(2*n) := by
        rw [Nat.mul_comm n (2*n)]
        exact Nat.mul_le_mul_left _ (by omega)
      have pc : 2*(s*e) > 0 := by omega
      have pd : 0 < 4*n*(s*e) := by
        exact Nat.mul_pos (by omega) (by omega)
      have pe : P*e = 2*(4*n*(s*e)) := by unfold P; ring
      omega
    rw [hem,mul_add,add_mul]
    omega
  have he₄ : h*e ≤ 64*(L/s) := by
    apply le_of_mul_le_mul_left _ hp
    rw [Nat.mul_left_comm, Nat.mul_left_comm s 64]
    have hh := Nat.mul_le_mul_left h he₁
    have := div_half hp hL
    omega
  have he₅ : (h+2)*(e+1) ≤ 195*(L/s) := by
    rw [Nat.mul_succ, Nat.add_mul]
    omega
  have hP : P ≤ 512*(L/s) := by unfold P; omega
  refine forbidden (m:=m) (e:=e) hU hem.le hsize hg hr hr' hl hT ?_ ?_ ?_
  · refine lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num) ?_) hT'
    unfold tolerance
    omega
  · rw [Nat.add_mul]
    omega
  · unfold gap tolerance
    omega

end Bounds.Ladder
