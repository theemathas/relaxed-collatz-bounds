import Bounds.BasinPressureSlope
import Bounds.RejoinGate

/-!
# Retaining the first crossing length in a conditional comparison

At a crossing after k fresh bits the extra up count is forced
by k. At most K+2k+1 consecutive candidate states occur. Each
candidate separately permutes the still unread high bits.
-/
noncomputable section
namespace Bounds.BasinMean
open Density Rejoin Speed RelaxedCollatz Real Finset
open scoped Classical

variable {x i n t p k j z K : ℕ} {θ : ℝ}

def extra (k : ℕ) := Nat.log 3 (2^k)
def start (x i k : ℕ) := ⌊value x (best i x+extra k) (i+k)⌋₊

theorem extra_exact (hl : 1 ≤ ratio p k) (hr : ratio p k ≤ 2) : extra k = p := by
  rw [ratio,le_div_iff₀ (by positivity),one_mul] at hl
  rw [ratio,div_le_iff₀ (by positivity)] at hr
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact_mod_cast hl
  have he : 2^k ≤ 2*3^p := by exact_mod_cast hr
  rw [pow_succ']
  exact he.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))

theorem extra_le (hl : 1 ≤ ratio p k) : p ≤ k := by
  rw [ratio,le_div_iff₀ (by positivity),one_mul] at hl
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤3) p).trans (by exact_mod_cast hl))

private theorem window (hl : 1 ≤ ratio p k) (hr : ratio p k ≤ 2)
    (hj : j ≤ p)
    (h₁ : value x (best i x) i ≤ ratio p k*z)
    (h₂ : ratio p k*z ≤ value x (best i x) i + K + 2*j) :
    ∃ f ≤ K+2*k, z = start x i k + f := by
  let A := value x (best i x+p) (i+k)
  have he : ratio p k*A = value x (best i x) i := by
    unfold A value ratio
    rw [pow_add,pow_add]
    field_simp
  have hh : A ≤ z :=
    le_of_mul_le_mul_left (he.trans_le h₁) (ratio_pos ..)
  have h₃ : (z:ℚ) ≤ A+(K+2*k) := by
    apply le_of_mul_le_mul_left _ (ratio_pos p k)
    rw [mul_add,he]
    have ht := le_mul_of_one_le_left (by positivity : (0:ℚ) ≤ K+2*k) hl
    linarith only [ht,h₂,show (j:ℚ) ≤ k by exact_mod_cast hj.trans (extra_le hl)]
  have h₄ : ⌊A⌋₊ ≤ z := Nat.floor_le_of_le hh
  have h₅ : z < ⌊A⌋₊+(K+2*k)+1 := by
    exact_mod_cast (show (z:ℚ)<⌊A⌋₊+(K+2*k)+1 by linarith only [h₃,Nat.lt_floor_add_one A])
  rw [start,extra_exact hl hr]
  exact ⟨z-⌊A⌋₊,by omega,(Nat.add_sub_of_le h₄).symm⟩

def CrossingWindows (K : ℕ) : Prop :=
  ∀ x i n t : ℕ, 3^t ≤ 2^n → best (i+n) x ≤ best i x+t →
    ∃ k ≤ n, ∃ f ≤ K+2*k, extra k + best (n-k) (start x i k+f) ≤ t

theorem windows : ∃ K : ℕ, CrossingWindows K := by
  obtain ⟨K,hK⟩ := cap
  refine ⟨K,?_⟩
  intro x i n t ht h
  let A := best i x
  obtain ⟨z,w⟩ := best_run (i+n) x
  obtain ⟨a,b,y,p,q,ha⟩ := split_down w (Nat.le_add_right i n)
  rw [Nat.add_sub_cancel_left] at q
  have hA : A ≤ a := best_le p
  let r := a-A
  have he : A+r=a := Nat.add_sub_of_le hA
  have ht' : r+b ≤ t := by change _ ≤ A+t at h;omega
  have hu := (Nat.pow_le_pow_right (by decide : 0 < 3) ht').trans ht
  obtain ⟨j,k,u,l,hj,hk,p',q',e,hl,hh,h₃⟩ := crossing q hu
  have h₁ := hK _ _ _ _ p
  rw [←he] at p
  obtain ⟨h₄,h₅⟩ := Rejoin.compose p h₁ hh p' h₃
  obtain ⟨f,hf,hu⟩ := window hl hh (Nat.le_add_left j r) h₄ h₅
  refine ⟨k,hk,f,hf,?_⟩
  rw [←hu,extra_exact hl hh]
  have := best_le q'
  omega

theorem start_shift (d r i k y : ℕ) :
    start (d+2^i*(r+2^k*y)) i k =
      start (d+2^i*r) i k + 3^(best i d+extra k)*y := by
  unfold start
  rw [best_shift,best_shift,show d+2^i*(r+2^k*y) = d+2^i*r+2^(i+k)*y by rw [pow_add];ring]
  let l := best i d+extra k
  have he : value (d+2^i*r+2^(i+k)*y) l (i+k) =
      value (d+2^i*r) l (i+k) + ↑(3^l*y:ℕ) := by
    unfold value
    push_cast
    field_simp
  rw [he,Nat.floor_add_natCast (by unfold value; positivity)]

def ticket (θ : ℝ) (i n d k f x : ℕ) :=
  exp (-θ*extra k) * exp (-θ*best (n-k) (start (d+2^i*x) i k+f))

theorem ticket_avg (θ : ℝ) (hk : k ≤ n) (i d f : ℕ) :
    avg n (ticket θ i n d k f) = exp (-θ*extra k)*moment (n-k) (-θ) := by
  have ha : avg n (ticket θ i n d k f) =
      avg k (fun r => avg (n-k) (fun y => ticket θ i n d k f (r+2^k*y))) := by
    rw [←avg_split,Nat.add_sub_of_le hk]
  rw [ha]
  have hh (r : ℕ) : avg (n-k) (fun y => ticket θ i n d k f (r+2^k*y)) =
      exp (-θ*extra k)*moment (n-k) (-θ) := by
    have h₃ : 3^(best i d+extra k)%2 ≠ 0 := by rw [three_pow_odd];decide
    simp only [ticket,start_shift,add_right_comm _ (_ * _) f,avg_mul]
    rw [avg_odd (fun x => exp (-θ*best (n-k) x)) (fun x => by simp only [best_mod])
      _ _ h₃,moment]
  simp only [hh,avg_const]

end Bounds.BasinMean
