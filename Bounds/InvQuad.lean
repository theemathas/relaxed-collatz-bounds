import Bounds.InvVerified
import Bounds.InvReplace

/-! Iterate the inverse construction with an exact operation budget. -/

namespace Bounds.Inverse
open RelaxedCollatz

theorem small_bound (t : ℕ) : ∃ m, ∀ y : ℕ, y%3 ≠ 0 → y ≤ t → Within 1 y m := by
  induction t with
  | zero => exact ⟨0,fun y hy h => by omega⟩
  | succ t ih =>
    obtain ⟨m,hm⟩ := ih
    by_cases h : (t+1)%3 = 0
    · exact ⟨m,fun y hy he => hm y hy (by omega)⟩
    have hc : Nat.Coprime (t+1) 3 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h' => h (Nat.mod_eq_zero_of_dvd h'))).symm
    obtain ⟨n,hn⟩ := reach_within (reach_coprime 1 (t+1) (by decide) (by omega) hc)
    refine ⟨m+n,?_⟩
    intro y hy h
    rcases Nat.eq_or_lt_of_le h with rfl|h
    · exact hn.weaken (by omega)
    · exact (hm y hy (by omega)).weaken (by omega)

theorem halve {k : ℕ} (hd : ∀ y, limit ≤ y → y%3 ≠ 0 → Dec y (k*Nat.log 2 y))
    {y : ℕ} (hy : 2*limit ≤ y) (hu : y%3 ≠ 0) :
    ∃ z, z%3 ≠ 0 ∧ Within z y (2000 * (k * Nat.log 2 y)) ∧ 2*z ≤ y := by
  suffices ∀ i : ℕ, ∃ x, x%3 ≠ 0 ∧ Within x y (i * (k * Nat.log 2 y)) ∧ x ≤ y ∧
      (2*x ≤ y ∨ 2000*x + i*y ≤ 2000*y) by
    obtain ⟨z,hz,p,_,h⟩ := this 2000
    exact ⟨z,hz,p,by omega⟩
  intro i
  induction i with
  | zero => exact ⟨y,hu,⟨0,0,.nil _,by simp⟩,by omega,by simp⟩
  | succ i ih =>
    obtain ⟨x,hx,p,hxy,h⟩ := ih
    rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm (i * (k * Nat.log 2 y))]
    by_cases hs : 2*x ≤ y
    · exact ⟨x,hx,p.weaken (by omega),hxy,.inl hs⟩
    obtain ⟨z,hz,q,hzx⟩ := hd x (by omega) hx
    have hm := Nat.mul_le_mul_left k (Nat.log_mono_right (b:=2) hxy)
    exact ⟨z,hz,(q.weaken hm).append p,by omega,.inr (by omega)⟩

theorem quadratic :
    ∃ C : ℕ, ∀ y : ℕ, y%3 ≠ 0 →
      ∃ a b : ℕ, Runs 1 a b y ∧ a+b ≤ C * (Nat.log 2 y)^2 := by
  obtain ⟨k,hd⟩ := descent loc rep
  obtain ⟨m,hm⟩ := small_bound (2*limit)
  let K := 2000*k
  have all : ∀ y : ℕ, y%3 ≠ 0 → Within 1 y (K * (Nat.log 2 y)^2 + m) := by
    intro y
    induction y using Nat.strong_induction_on with
    | h y ih =>
      intro hu
      by_cases hs : y ≤ 2*limit
      · exact (hm y hu hs).weaken (by omega)
      obtain ⟨z,hz,p,h⟩ := halve hd (by omega : 2*limit ≤ y) hu
      have hl : Nat.log 2 z + 1 ≤ Nat.log 2 y := by
        rw [← Nat.log_mul_base (by decide) (by omega : z ≠ 0)]
        exact Nat.log_mono_right (by omega)
      have hb : Nat.log 2 y + (Nat.log 2 z)^2 ≤ (Nat.log 2 y)^2 := by
        have h' := Nat.mul_le_mul_left (Nat.log 2 y) hl
        have h'' := Nat.mul_le_mul_left (Nat.log 2 z) (show Nat.log 2 z ≤ Nat.log 2 y by omega)
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (Nat.log 2 y) (Nat.log 2 z)] at h'
        rw [sq,sq]
        omega
      apply ((ih z (by omega) hz).append p).weaken
      rw [Nat.add_comm _ (2000 * _),← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.mul_add]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left K hb) _
  refine ⟨K+m,?_⟩
  intro y hu
  by_cases h : y = 1
  · exact ⟨0,0,h ▸ Runs.nil 1,by omega⟩
  have hp : 1 ≤ (Nat.log 2 y)^2 := Nat.one_le_pow _ _ (Nat.log_pos (by decide) (by omega))
  change Within 1 y _
  apply (all y hu).weaken
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right m hp) _

end Bounds.Inverse
