import Bounds.LadderVariableMark

/-! Shorten ordinary blocks with the remaining height. The square-root
correction telescopes down to a fixed terminal cutoff. -/

noncomputable section
namespace Bounds.Variable
open Real Density Finset
open scoped Classical

variable {M L l : ℝ} {x y b : ℕ}

def slack (M : ℝ) (x : ℕ) := rate*log x + 100000*√(M*log x)

def deviation (M : ℝ) (b : ℕ) := √(M / b)

private theorem slack_drop (hm : 1 ≤ M) (hb : 10000*M ≤ b)
    (h : L ≤ 3*b) (hl : 0 ≤ l) (hd : l+b/50 ≤ L) :
    100000*√(M*l)+30+61*√(M*b) ≤ 100000*√(M*L) := by
  have hp := zero_le_one.trans hm
  have hb₁ : (1:ℝ) ≤ b := by linarith
  have hL : 0 ≤ L := by linarith
  have hs : 1 ≤ √(M*b) := by
    apply Real.one_le_sqrt.mpr
    exact one_le_mul_of_one_le_of_one_le hm hb₁
  have ht : √(M*l) + √(M*b)/1000 ≤ √(M*L) := by
    apply Real.le_sqrt_of_sq_le
    rw [add_sq,Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity)]
    have hq : √(M*l)*√(M*b) ≤ 2*(M*b) := by
      nlinarith only [sq_nonneg (√(M*l)-√(M*b)),sq_sqrt (mul_nonneg hp hl),
        sq_sqrt (mul_nonneg hp (Nat.cast_nonneg b)),mul_le_mul_of_nonneg_left hd hp,
        mul_le_mul_of_nonneg_left h hp,mul_nonneg hp (Nat.cast_nonneg b)]
    linarith only [hq,mul_le_mul_of_nonneg_left hd hp,mul_nonneg hp (Nat.cast_nonneg b)]
  linarith only [hs,ht]

private theorem on_rate (hm : 1 ≤ M) (hb : 10000*M ≤ b)
    (hg : ¬ High b (deviation M b) x) :
    (ups b x:ℝ)-b/2 ≤ √(M*b) ∧ (ups b x:ℝ)-b/2 ≤ b/100 := by
  have hp : 0 < (b:ℝ) := by linarith
  have hn : 0 ≤ M := zero_le_one.trans hm
  have he : deviation M b * b = √(M*b) := by
    unfold deviation
    calc
      _ = √(M/b) * √((b:ℝ)^2) := by rw [Real.sqrt_sq hp.le]
      _ = _ := by
        rw [←sqrt_mul (by positivity)]
        congr 1
        field_simp
  have hh : √(M*b) ≤ (b:ℝ)/100 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_right hb hp.le]⟩
  have h := le_of_not_gt hg
  constructor <;> linarith only [h,hh,he,Real.sqrt_nonneg (M*b)]

theorem ordinary (hx : 0 < x) (hm : 1 ≤ M)
    (hb : 10000*M ≤ b) (hbx : 2*(b:ℝ) ≤ log x) (hxb : log x ≤ 3*b)
    (hg : ¬ High b (deviation M b) x) :
    ∃ i j z, Mark x i j z 0 ∧ z < x ∧
      (i:ℝ)+j+slack M z ≤ slack M x := by
  obtain ⟨y,p⟩ := ups_trace b x
  obtain ⟨h₁,h₂⟩ := on_rate hm hb hg
  have hb' : 200 ≤ (b:ℝ) := by linarith only [hm,hb]
  obtain ⟨i,j,z,f,p',hf,hz,ht⟩ := trim p hx hbx hb' h₂
  have h₃ := slack_drop hm hb hxb (log_nat_nonneg _) hz
  have h₄ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans timescale.1)
  have h₅ := mul_le_mul_of_nonneg_right timescale.2 (sqrt_nonneg (M*b))
  rw [Nat.eq_zero_of_le_zero hf] at p'
  refine ⟨i,j,z,p',?_,?_⟩
  · apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [←log_lt_log_iff (Nat.cast_pos.mpr (p'.path.pos hx)) (by positivity)]
    linarith only [hz,hb']
  unfold slack
  linarith only [h₃,h₄,h₅,ht]

end Bounds.Variable
