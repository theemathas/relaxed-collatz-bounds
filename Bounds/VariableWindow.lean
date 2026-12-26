import Bounds.VariablePulse
import Bounds.VariableCut

/-! Local tests from a shifted family. This includes every nearby
starting exponent a ≥ m which is consistent with the slope and error
bounds, and charges a - m as part of the up count. -/

noncomputable section
namespace Bounds.Variable
open Density Aggregate Finset Real
open scoped Classical

variable {x a j m h y u b z N : ℕ} {l E d P K D : ℝ}

def Window (m j h : ℕ) (E d : ℝ) (x : ℕ) :=
  0 < x ∧ ∃ a y u b z e : ℕ, m ≤ a ∧ slope a j ≤ 1 ∧
    slope a j*x ≤ y ∧ (y:ℝ) ≤ slope a j*x+16 ∧ Trace y u b z e ∧
    b ≤ h ∧ (e:ℝ) ≤ E ∧ d ≤ (b:ℝ)/2 - ((a:ℝ)-m) - u

theorem start_floor (a m : ℕ) (v j : ℕ) :
    (3:ℝ)^(a-m)*(((v/2^j:ℕ):ℝ) + ((v%2^j:ℕ):ℝ)/2^j) =
      slope (a-m) j*v := by
  have h : ((v%2^j:ℕ):ℝ)+2^j*((v/2^j:ℕ):ℝ) = v := by exact_mod_cast Nat.mod_add_div v (2^j)
  unfold Density.slope
  field_simp
  linarith only [h]

theorem scale (hm : m ≤ a) (j : ℕ) :
    slope (a-m) j * 3^m = slope a j := by
  rw [Density.slope,Density.slope,div_mul_eq_mul_div,←pow_add,Nat.sub_add_cancel hm]

theorem smear (hm : m ≤ a) (hs : slope a j ≤ 1)
    (h₁ : slope a j*((↑(x+1:ℕ)):ℝ) ≤ y) (h₂ : (y:ℝ) ≤ slope a j*((↑(x+1:ℕ)):ℝ)+16)
    (hu : u < 3^m) :
    let v := u+3^m*x
    Start (((v%2^j:ℕ):ℝ)/2^j) (v/2^j) (a-m) y := by
  unfold Start
  dsimp only
  rw [start_floor]
  push_cast at h₁ h₂ ⊢
  have h₃ := scale hm j
  have hu' : (u:ℝ) ≤ 3^m := by exact_mod_cast hu.le
  constructor
  · linarith only [h₁,h₃,congrArg (·*(x:ℝ)) h₃,
      mul_le_mul_of_nonneg_left hu' (slope_pos (a-m) j).le]
  linarith only [h₂,hs,congrArg (·*(x:ℝ)) h₃,
    mul_nonneg (slope_pos (a-m) j).le (Nat.cast_nonneg u)]

structure Law (P K : ℝ) : Prop where
  hp : 1 ≤ P
  hk : 1 ≤ K
  estimate : ∀ l : ℝ, 0 < l → ∀ b : ℕ, Estimate b (P/l) l (K*(1+l^2*b))

theorem law : ∃ P K, Law P K := by
  obtain ⟨P,K,hP,hK,h⟩ := uniform
  exact ⟨P,K,hP,hK,h⟩

theorem lift_window (hP : 0 ≤ P) (hl : 0 < l) (hh : Window m j h E d (x+1))
    (hu : u < 3^m) :
    pulse (P/l) l (exp (l*d - P*E)) j h (u+3^m*x) := by
  obtain ⟨_,a,y,i,b,z,e,hm,hs,h₁,h₂,q,hb,he,hd⟩ := hh
  let v := u+3^m*x
  let w := ((v%2^j:ℕ):ℝ)/2^j
  have p : Path w (v/2^j) b (a-m+i) e := ⟨_,_,_,_,smear hm hs h₁ h₂ hu,q,rfl⟩
  have hw : 0 ≤ w := by unfold w; positivity
  have hc := cost_le (by positivity : 0 ≤ P/l) hw p
  rw [Nat.cast_add,Nat.cast_sub hm] at hc
  refine ⟨b,hb,?_⟩
  rw [payoff,exp_le_exp]
  have hq : l*(P/l) = P := by field_simp
  change l*d-P*E ≤ l*((b:ℝ)/2-cost (P/l) w (v/2^j) b)
  linarith only [mul_le_mul_of_nonneg_left hc hl.le,mul_le_mul_of_nonneg_left hd hl.le,
    mul_le_mul_of_nonneg_left he hP,congrArg (·*(e:ℝ)) hq]

theorem mass_window (p : Law P K) (hl : 0 < l) (hN : 2^(j+h) ≤ 3^m*N)
    (hd : P*E + K*(1+l^2*h) + D ≤ l*d) :
    mass N (Window m j h E d) ≤ 3*N*exp (-D) := by
  have hp : 0 < P := lt_of_lt_of_le zero_lt_one p.hp
  apply project (fun x => Nat.lt_irrefl _ x.1) (by positivity : 0 ≤ P/l) hl
    (exp_pos (l*d-P*E)).le (exp_pos (-D)).le (p.estimate l hl h) _ hN
  · exact fun _ hx _ hu => lift_window hp.le hl hx hu
  rw [←exp_add,exp_le_exp]
  linarith only [hd]

end Bounds.Variable
