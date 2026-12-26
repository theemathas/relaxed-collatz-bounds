import Bounds.Iteration

/-! A quantitative form of the path replacement argument. We use only
positive trajectories in the proof, including the lifted loops. -/

namespace Bounds
open RelaxedCollatz

theorem ratio_pos (a b : ℕ) : 0 < ratio a b := by unfold ratio; positivity

theorem ratio_append (a b i j : ℕ) :
    ratio (a+i) (b+j) = ratio a b * ratio i j := by
  simp only [ratio,pow_add]
  field_simp

/-- A bounded local word, with a uniform lower bound on the gain. -/
def Short (y : ℕ) : Prop :=
  ∃ a b z, Runs y a b z ∧ a+b ≤ 200 ∧ 1001/1000 ≤ ratio a b ∧
    (y:ℚ) ≤ ratio a b * z ∧ ratio a b * z ≤ y + 3*(ratio a b-1)

/-- Divisibility at an offset e. The exponent h need not be minimal. -/
def Shadow (y j h : ℕ) (e : ℚ) : Prop :=
  j+h ≤ 200 ∧ 1 ≤ e ∧ e ≤ 5/2 ∧ 1 ≤ ratio j h ∧
    ∃ w : ℕ, (y:ℚ)+e = ratio j h * 2^26 * w

/-- A bounded-cost path ready for a loop, with the normalized shift d. -/
def Ready (x n : ℕ) (d : ℚ) : Prop :=
  ∃ a b y, Runs x a b y ∧ a+b ≤ n ∧ 12 ≤ a ∧ 151/1000 ≤ ratio a b ∧
    (x:ℚ)+d = ratio a b * (y+1)

/-- Local alternative and initial lift (A and B). -/
def LocalRule : Prop := ∀ y : ℕ, Short y ∨
  ∃ j h e, Shadow y j h e ∧ (50000 ≤ y → Ready y 300 e)

/-- Lift of a loop, including the extra final halving (C). -/
def LoopRule : Prop := ∀ y : ℕ, 0 < y →
  ∃ a b z, Runs y a b z ∧ a+b ≤ 2*Nat.log 2 (y+1)+8 ∧
    52/1000 ≤ ratio a b ∧ (y:ℚ)+1 = ratio a b * (z+1/2)

/-- The two outcomes after replacing the entire old path. -/
def Outcome (x n : ℕ) (d : ℚ) : Prop :=
  Descent x n ∨ (d ≤ 5/2 ∧ Ready x n d)

/-- Handoff at a normalized phase (D). The scaled divisibility condition
involves only natural powers and an integer multiplier w. -/
def ReplaceRule : Prop :=
  ∀ (x i h w : ℕ) (d : ℚ), 50000 ≤ x → x%4 = 3 → 12 ≤ i →
    1 ≤ ratio i h → ratio i h ≤ 2 → 1 ≤ d → d ≤ 8 →
    (x:ℚ)+d = ratio i h * 2^19 * w → Outcome x (i+h+100) d

theorem Outcome.weaken {x n m : ℕ} {d : ℚ} (p : Outcome x n d) (hn : n ≤ m) :
    Outcome x m d := by
  rcases p with p | ⟨hd,a,b,y,h,hb,h'⟩
  · exact .inl (p.weaken hn)
  · exact .inr ⟨hd,a,b,y,h,hb.trans hn,h'⟩

/-- Converts every terminal ratio and offset estimate to the same descent. -/
theorem finish {x n a b y : ℕ} (hx : 50000 ≤ x) (p : Runs x a b y) (h : a+b ≤ n)
    (hr : 1001/1000 ≤ ratio a b)
    (he : ratio a b * y ≤ x + 8 + 3*ratio a b) : Descent x n := by
  refine ⟨y,⟨a,b,p,h⟩,?_⟩
  have hx' : (50000:ℚ) ≤ x := by exact_mod_cast hx
  suffices (2001:ℚ)*y ≤ 2000*x by exact_mod_cast this
  by_cases hy : (y:ℚ) ≤ 3
  · linarith
  have hmul := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (le_of_not_ge hy))
  linarith

/-- If there is a 26-bit surplus now, a 19-bit surplus is available
at the normalized phase of the whole path. -/
theorem normalize {i B w x : ℕ} {d : ℚ} (hr : 1/128 ≤ ratio i B)
    (he : (x:ℚ)+d = ratio i B * 2^26 * w) :
    ∃ h W : ℕ, h ≤ B+7 ∧ 1 ≤ ratio i h ∧ ratio i h ≤ 2 ∧
      (x:ℚ)+d = ratio i h * 2^19 * W := by
  let h := Nat.clog 2 (3^i)
  have hb : h ≤ B+7 := by
    apply Nat.clog_le_of_le_pow
    unfold ratio at hr
    rw [le_div_iff₀ (by positivity)] at hr
    suffices (3:ℚ)^i ≤ 2^(B+7) by exact_mod_cast this
    rw [pow_add]
    linarith
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨h,2^l*w,hb,?_,?_,?_⟩
  · rw [ratio,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (3^i)
  · rw [ratio,div_le_iff₀ (by positivity)]
    suffices 2^h ≤ 2*3^i by exact_mod_cast this
    by_cases hp : 1 < 3^i
    · have hs : 0 < h := Nat.clog_pos (by decide) hp
      have ht : 2^(h-1) < 3^i := Nat.pow_pred_clog_lt_self (by decide) hp
      rw [show h = (h-1)+1 by omega,pow_succ']
      omega
    · have h0 : h = 0 := Nat.clog_of_right_le_one (by omega) _
      rw [h0,pow_zero]
      have hp' : 0 < 3^i := by positivity
      omega
  · have ht : (2:ℚ)^B * 2^26 = 2^h * 2^l * 2^19 := by
      rw [← pow_add,← pow_add,← pow_add,show B+26 = h+l+19 by omega]
    rw [he]
    unfold ratio
    push_cast
    field_simp
    linear_combination ((w:ℚ)/524288) * ht

end Bounds
