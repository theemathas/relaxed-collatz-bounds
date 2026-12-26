import Bounds.Horizon
import Bounds.PrefixUpper
import Bounds.Subquadratic

/-! Lifting a cheapest halving prefix into a positive progression
of pure ternary step. No record hypothesis or input positivity
is needed for the bound on the affine endpoint. -/
noncomputable section
namespace Bounds.Horizon
open RelaxedCollatz Density Prefix

variable {x a b z G B d y M : ℕ}

lemma endpoint (p : Runs x a b z) : z * 2^b ≤ 3^a * (x+2^b) := by
  induction p with
  | nil => simp
  | @up x z a b p ih =>
    rw [pow_succ,mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos b; omega))
  | @down x z a b p ih =>
    rw [pow_succ,←mul_assoc,show 2*x+2^b*2 = (x+2^b)*2 by ring,←mul_assoc]
    exact Nat.mul_le_mul_right _ ih

lemma translate (hz : z ≤ 2*3^a) :
    ∃ t i : ℕ, 0 < t ∧ t ≤ 3^a ∧ i ≤ 2 ∧ z+3^a = t+3^a*i := by
  have h : 0 < 3^a := by positivity
  by_cases he : z = 0
  · exact ⟨3^a,0,h,le_rfl,by decide,by simp [he]⟩
  by_cases hc : z ≤ 3^a
  · exact ⟨z,1,by omega,hc,by decide,by simp⟩
  exact ⟨z-3^a,2,by omega,by omega,le_rfl,by omega⟩

theorem lift_estimate (hd : d ≤ 2^B*3^G) :
    ∃ t i : ℕ, 0 < t ∧ t ≤ 3^(best B d+G) ∧ i ≤ 2 ∧
    ∀ y, 0 < y → tau (d+2^B*(3^G*y)) ≤
      best B d + B + tau (odd (best B d+G) t (y-1+i)) := by
  let A := best B d
  obtain ⟨z,q⟩ := best_run B d
  have hz : z ≤ 2*3^(A+G) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^B)
    apply le_trans (endpoint q)
    have hu : 2^B ≤ 2^B*3^G := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_add]
    unfold A
    nlinarith only [Nat.mul_le_mul_left (3^(best B d)) (Nat.add_le_add hd hu)]
  obtain ⟨t,i,ht,ht',hi,he⟩ := translate hz
  refine ⟨t,i,ht,ht',hi,?_⟩
  intro y hy
  have eq : z+3^A*(3^G*y) = odd (A+G) t (y-1+i) := by
    rw [←mul_assoc,←pow_add,odd,mul_add]
    have : 3^(A+G)*y = 3^(A+G)*(y-1)+3^(A+G) := by
      simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hy] using Nat.mul_succ (3^(A+G)) (y-1)
    omega
  rw [←eq]
  exact tau_path (by positivity) (runs_plus q _)

end Bounds.Horizon
