import Bounds.Weighted
import Bounds.Exponential

namespace Bounds
open RelaxedCollatz

theorem ratio_lower {x a b y : ℕ} (p : Runs x a b y) (hx : 0 < x) :
    (x:ℚ) ≤ ratio a b * y := by
  have h : (3:ℚ)^a*x ≤ 2^b*y := by exact_mod_cast (product_bounds p hx).1
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact h

namespace Cost

/-- Stability under a bounded number of descents only needs a wider
offset range and a slightly weaker lower bound on the ratio. -/
structure Global (x : ℕ) (W : ℕ → ℚ) (C : ℚ) : Prop extends Charge W C where
  window : ∀ (a b k t : ℕ) (d : ℚ),
    1 ≤ d → d ≤ 30000 → 1/8 ≤ ratio a b →
    (x:ℚ)+d = ratio a (b+k)*t → W (b+k) ≤ W b + C

theorem Global.shift {x a b y : ℕ} {W : ℕ → ℚ} {C : ℚ} (h : Global x W C)
    (hx : 0 < x) (p : Runs x a b y)
    (hl : 1 ≤ ratio a b) (hu : ratio a b ≤ 2)
    (ho : ratio a b*y ≤ (x:ℚ)+22022) : Local y (fun i => W (b+i)) C := by
  refine ⟨⟨h.large,fun _ _ ij => h.mono (Nat.add_le_add_left ij b),?_⟩,?_⟩
  · intro j
    exact h.step (b+j)
  · intro i j k t d hd hd' hs he
    let e := ratio a b * (y+d) - x
    have hL : 1 ≤ e := by
      unfold e
      linarith [ratio_lower p hx, mul_le_mul_of_nonneg_left hd (ratio_pos a b).le]
    have hU : e ≤ 30000 := by
      unfold e
      linarith [mul_le_mul_of_nonneg_left hd' (ratio_pos a b).le]
    have hr : 1/8 ≤ ratio (a+i) (b+j) := by
      rw [ratio_append]
      linarith [mul_le_mul_of_nonneg_left hs (ratio_pos a b).le]
    have eq : (x:ℚ)+e = ratio (a+i) (b+j+k)*t := by
      unfold e
      rw [Nat.add_assoc,ratio_append,he]
      ring
    simpa only [Nat.add_assoc] using h.window (a+i) (b+j) k t e hL hU hr eq

theorem double_aux {x S : ℕ} {W : ℕ → ℚ} {C : ℚ} (h : Global x W C)
    (small : ∀ y : ℕ, 0 < y → y ≤ 50000 → Within y 1 S)
    (hx : 0 < x) (fuel : ℕ) {a b y : ℕ} (p : Runs x a b y)
    (hl : 1 ≤ ratio a b) (hf : 2 < ratio a b + fuel/1000)
    (ho : ratio a b*y + 22*fuel ≤ (x:ℚ)+22022) :
    ∃ i j z, Runs x i j z ∧ 2 < ratio i j ∧
      W j ≤ W b + fuel*11000000000*C + (S+6) := by
  have hc := h.large
  induction fuel generalizing a b y with
  | zero =>
    norm_num at hf
    exact ⟨a,b,y,p,hf,by norm_num;linarith [Nat.cast_nonneg (α:=ℚ) S]⟩
  | succ fuel ih =>
    have hcost : (0:ℚ) ≤ fuel*11000000000*C :=
      mul_nonneg (by positivity) (by linarith)
    push_cast at hf ho ⊢
    have hS := Nat.cast_nonneg (α:=ℚ) S
    by_cases hu : 2 < ratio a b
    · exact ⟨a,b,y,p,hu,by linarith⟩
    have hy := Within.pos (n:=a+b) (x:=x) (y:=y) ⟨_,_,p,le_rfl⟩ hx
    by_cases hs : y ≤ 50000
    · obtain ⟨i,j,q,hc'⟩ := small y hy hs
      have hj := h.toCharge.bound (by omega : b+j+2*3 ≤ b+(S+6))
      push_cast at hj
      refine ⟨_,_,_,(p.append q).append (pad_one 3),?_,by linarith⟩
      have hq : 1 ≤ ratio i j := by
        have hy' : (1:ℚ) ≤ y := by exact_mod_cast hy
        have ht := ratio_lower q hy
        norm_num at ht
        exact hy'.trans ht
      rw [ratio_append,ratio_append,show ratio 3 (2*3) = 64/27 by norm_num [ratio]]
      linarith [mul_le_mul_of_nonneg_left hq (ratio_pos a b).le]
    have loc := h.shift hx p hl (le_of_not_gt hu)
      (by linarith [Nat.cast_nonneg (α:=ℚ) fuel])
    obtain ⟨i,j,z,q,hs,he,hw⟩ := paid_gain loc (by omega)
    change W (b+j) ≤ W (b+0)+11000000000*C at hw
    rw [Nat.add_zero] at hw
    by_cases ht : 2 < ratio (a+i) (b+j)
    · exact ⟨_,_,_,p.append q,ht,by linarith⟩
    have gain : ratio a b + 1/1000 ≤ ratio (a+i) (b+j) := by
      rw [ratio_append]
      linarith [mul_le_mul_of_nonneg_left hs (ratio_pos a b).le]
    have hn : ratio (a+i) (b+j)*z + 22*fuel ≤ (x:ℚ)+22022 := by
      rw [ratio_append] at ht ⊢
      linarith [mul_le_mul_of_nonneg_left he (ratio_pos a b).le]
    obtain ⟨u,v,Z,g,hr,hj⟩ := ih (p.append q) (by linarith) (by linarith) hn
    exact ⟨u,v,Z,g,hr,by linarith⟩

/-- Any charge satisfying the comparison-interval estimates lets us
more than double the input ratio at cost bounded by an absolute
multiple of C. The quantifiers are uniform in x, W and C. -/
theorem double : ∃ A : ℕ, 1 ≤ A ∧ ∀ (x : ℕ) (W : ℕ → ℚ) (C : ℚ),
    0 < x → Global x W C →
    ∃ i j z, Runs x i j z ∧ 2 < ratio i j ∧ W j ≤ W 0 + A*C := by
  obtain ⟨S,hs⟩ := small_bound 50000
  refine ⟨S+12000000000000,by omega,?_⟩
  intro x W C hx h
  obtain ⟨i,j,z,p,hr,hw⟩ := double_aux h hs hx 1001 (.nil x)
    (by norm_num [ratio]) (by norm_num [ratio]) (by norm_num [ratio])
  refine ⟨i,j,z,p,hr,?_⟩
  push_cast at hw ⊢
  linarith [h.large,mul_le_mul_of_nonneg_left h.large (Nat.cast_nonneg (α:=ℚ) S)]

end Cost
end Bounds
