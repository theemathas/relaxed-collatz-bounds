import Bounds.CouplingGap
import Bounds.LadderSingleWait

/-! A comparison potential for the two ordinary paths. The bounded
term in the count gap pays for mismatches. During runs of matched
parities the expected waiting time pays for the affine corrections. -/
noncomputable section
namespace Bounds.Coupling
open Single (W)
open Real

def V (d : ℕ) (u v : ℝ) : ℝ :=
  1000000000*(1-0.995^d)+0.99^d*(u+4*v)

def pot (d x y : ℕ) := V d (amp d x y) (W d x y)

variable {q u v a b i j : ℝ} {x y s d : ℕ}

theorem amp_nonneg (d x y : ℕ) : 0 ≤ amp d x y := sqrt_nonneg _

theorem pot_nonneg (d x y : ℕ) : 0 ≤ pot d x y := by
  have := amp_nonneg d x y
  have : 0 ≤ 1-(0.995:ℝ)^d := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  unfold pot V
  positivity

theorem W_bound (d x y : ℕ) : (W d x y:ℝ) ≤ d+4 := by
  cases d with
  | zero => norm_num [W,Single.ν,Single.agree,Nat.ModEq,Nat.mod_one]
  | succ d => exact_mod_cast Single.W_linear (Nat.succ_pos _) x y

theorem pot_upper (d x y : ℕ) :
    pot d x y ≤ 1000000000+amp d x y+4*(d+4:ℝ) := by
  have := amp_nonneg d x y
  have h : (0.99:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold pot V
  linarith only [W_bound d x y,
    mul_le_of_le_one_left (show 0 ≤ amp d x y + 4*(W d x y:ℝ) by positivity) h,
    show (0:ℝ) ≤ 0.995^d by positivity]

theorem pot_zero (x y : ℕ) : pot 0 x y = amp 0 x y + 8 := by
  norm_num [pot,V,W,Single.ν,Single.agree,Nat.ModEq,Nat.mod_one]


private theorem pay (d : ℕ) :
    ((d:ℝ)+1)*0.99^d ≤ 200*0.995^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h : (0.99:ℝ)^d ≤ 0.995^d := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    push_cast
    rw [pow_succ,pow_succ]
    linarith [show (0:ℝ) ≤ 0.995^d by positivity]

theorem V_match (d : ℕ) (hq : 0.999 ≤ q) (hu : q ≤ 1) (hu₀ : 0 ≤ u)
    (ha : a ≤ 0.71*u+1) (hb : b ≤ 1.23*u+1) (hi : i ≤ v)
    (he : i+j+2=2*v) :
    V d a i+q*V d b j ≤ (1+q)*V d u v := by
  have h : a+4*i+q*(b+4*j) ≤ (1+q)*(u+4*v) := by
    linarith only [ha,mul_le_mul_of_nonneg_left hb (show 0 ≤ q by linarith),
      mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hu),
      congrArg (q * ·) he, mul_le_mul_of_nonneg_right hu hu₀, hu₀,hq]
  unfold V
  linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 0.99^d by positivity)]

theorem V_jump (d : ℕ) (hq : 0.999 ≤ q) (hu : q ≤ 1) (hu₀ : 0 ≤ u)
    (ha : a ≤ 0.71*u+1) (hb : b ≤ 1.23*u+1)
    (hi : i ≤ d+6) (hj : j ≤ d+4) (h₀ : 0 ≤ b+4*j) (hv : 0 ≤ v) :
    V (d+2) a i+q*V d b j ≤ (1+q)*V (d+1) u v := by
  have h : (a+4*i)*0.99^2+q*(b+4*j) ≤ 1.97*u+25*((d:ℝ)+1)+25 := by
    linarith only [ha,hb,hi,hj,hu₀,mul_le_of_le_one_left h₀ hu,Nat.cast_nonneg (α:=ℝ) d]
  have h' : 1.97*u ≤ (1+q)*0.99*(u+4*v) := by nlinarith
  unfold V
  simp only [pow_succ]
  have h₁ : 0 ≤ (0.99:ℝ)^d := by positivity
  have h₂ : 0 ≤ (0.995:ℝ)^d := by positivity
  linarith only [mul_le_mul_of_nonneg_right h h₁, mul_le_mul_of_nonneg_right h' h₁,
    pay d, mul_le_mul_of_nonneg_right hq h₂, h₂,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) h₁]

end Bounds.Coupling
