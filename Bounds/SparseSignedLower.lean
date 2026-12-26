import Bounds.SparseSignedSplit
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Fintype.Prod

/-! No uniform polylogarithmic dependence on the signed constant.
Use c = 5^(k+1), target one, and a family of 5^k sources below c.
A prescribed count pair can handle at most one of these sources. -/

namespace Bounds.Signed

private theorem power_separation {k n : ℕ} (hn : 0 < n)
    (he : 1 ≡ 16^n [MOD 5^(k+1)]) : 5^k ≤ n := by
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ 16^n)).mp he
  have hv := Nat.emultiplicity_pow_sub_pow (by decide : Nat.Prime 5)
    (by decide : Odd 5) (by decide : 5 ∣ 16-1) (by decide : ¬5 ∣ 16) n
  have h₁ : emultiplicity (5:ℕ) (16-1) = ((1:ℕ):ℕ∞) :=
    emultiplicity_eq_coe.mpr (by decide)
  rw [one_pow,h₁] at hv
  rw [pow_dvd_iff_le_emultiplicity,hv,Nat.add_comm k,ENat.coe_add] at h
  exact Nat.le_of_dvd hn (pow_dvd_iff_le_emultiplicity.mpr
    ((ENat.add_le_add_iff_left (by simp)).mp h))

private theorem source_unique {k i j : ℕ} (hi : i < 5^k) (hj : j < 5^k)
    (h : 16^i ≡ 16^j [MOD 5^(k+1)]) : i = j := by
  have lt (u v : ℕ) (hv : v < 5^k) (hlt : u < v)
      (he : 16^u ≡ 16^v [MOD 5^(k+1)]) : False := by
    have hd : 1 ≡ 16^(v-u) [MOD 5^(k+1)] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (((by decide : Nat.Coprime 5 16).pow_left (k+1)).pow_right u)
      rw [mul_one,← pow_add,Nat.add_sub_of_le hlt.le]
      exact he
    have := power_separation (by omega) hd
    omega
  exact le_antisymm (le_of_not_gt (fun h' => lt _ _ hi h' h.symm))
    (le_of_not_gt (fun h' => lt _ _ hj h' h))

private theorem reachable_source (k j : ℕ) :
    0 < 16^j % 5^(k+1) ∧ Path (5^(k+1)) ↑(16^j % 5^(k+1):ℕ) 1 := by
  have hp : 0 < 16^j % 5^(k+1) := by
    by_contra! hz
    have hd := Nat.dvd_of_mod_eq_zero (show 16^j % 5^(k+1) = 0 by omega)
    have hd' := dvd_trans (dvd_pow_self (5:ℕ) (Nat.succ_ne_zero k)) hd
    exact (by decide : ¬5 ∣ 16) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd')
  have hc : (5^(k+1):ℤ).natAbs.Coprime 6 := by
    rw [Int.natAbs_pow]
    exact (by decide : Nat.Coprime 5 6).pow_left _
  refine ⟨hp,(reach_iff hc (by positivity) (by positivity) (by decide) (by decide)).mpr ?_⟩
  refine ⟨0,4*j,?_⟩
  have h : 16^j % 5^(k+1) ≡ 16^j [MOD 5^(k+1)] := Nat.mod_mod _ _
  have he := Nat.modEq_iff_dvd.mp h
  rw [pow_mul,pow_zero,mul_one,one_mul]
  push_cast at he
  exact he

private theorem same_counts {k i j a b : ℕ} (hi : i < 5^k) (hj : j < 5^k)
    (p : Counted (5^(k+1)) ↑(16^i % 5^(k+1):ℕ) a b 1)
    (q : Counted (5^(k+1)) ↑(16^j % 5^(k+1):ℕ) a b 1) : i = j := by
  have m (u : ℕ) (r : Counted (5^(k+1)) ↑(16^u % 5^(k+1):ℕ) a b 1) :
      3^a * 16^u ≡ 2^b [MOD 5^(k+1)] := by
    have h : 16^u % 5^(k+1) ≡ 16^u [MOD 5^(k+1)] := Nat.mod_mod _ _
    apply (h.symm.mul_left _).trans
    rw [Nat.modEq_iff_dvd]
    push_cast
    simpa only [mul_one,Int.cast_ofNat] using r.congruent
  exact source_unique hi hj (Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 5 3).pow_left (k+1)).pow_right a)
    ((m _ p).trans (m _ q).symm))

/-- Whenever A B < 5^k, at least one source below 5^(k+1) is
reachable to 1 but admits no path with fewer than A ups and B downs
simultaneously. -/
theorem hard_box (k A B : ℕ) (hT : A*B < 5^k) :
    ∃ x : ℕ, 0 < x ∧ x < 5^(k+1) ∧ Path (5^(k+1)) x 1 ∧
      ∀ a b, Counted (5^(k+1)) x a b 1 → A ≤ a ∨ B ≤ b := by
  by_contra! bad
  have ex (i : Fin (5^k)) : ∃ z : Fin A × Fin B,
      Counted (5^(k+1)) ↑(16^i.val % 5^(k+1):ℕ) z.1.val z.2.val 1 := by
    obtain ⟨h,p⟩ := reachable_source k i.val
    obtain ⟨a,b,q,ha,hb⟩ := bad _ h (Nat.mod_lt _ (by positivity)) p
    exact ⟨(⟨a,by omega⟩,⟨b,by omega⟩),q⟩
  choose f hf using ex
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_fin,Fintype.card_prod] using hT)
  have hi := hf i
  rw [he] at hi
  exact hne (Fin.ext (same_counts i.isLt j.isLt hi (hf j)))

theorem hard_source (k T : ℕ) (hT : T^2 < 5^k) :
    ∃ x : ℕ, 0 < x ∧ x < 5^(k+1) ∧ Path (5^(k+1)) x 1 ∧
      ∀ a b, Counted (5^(k+1)) x a b 1 → T ≤ a+b := by
  obtain ⟨x,hx,hu,p,h⟩ := hard_box k T T (by simpa only [pow_two] using hT)
  exact ⟨x,hx,hu,p,fun a b q => by have := h a b q; omega⟩

/-- For c = 5^(2k+2), a reachable pair (x,1) with x < c requires
length at least (2/5)√c. Hence no polylogarithmic bound jointly in
c and both endpoints can hold. -/
theorem joint_lower (k : ℕ) :
    let c := (5:ℕ)^(2*k+2)
    ∃ x : ℕ, 0 < x ∧ x < c ∧ Path c x 1 ∧
      ∀ a b, Counted c x a b 1 → 4*c ≤ 25*(a+b)^2 := by
  have ht : (2*5^k)^2 < 5^(2*k+1) := by
    rw [pow_succ 5 (2*k),Nat.mul_comm 2 k,pow_mul,mul_pow]
    have hp : 0 < (5^k)^2 := by positivity
    omega
  obtain ⟨x,hx,hu,p,lower⟩ := hard_source (2*k+1) (2*5^k) ht
  dsimp only
  refine ⟨x,hx,hu,?_,?_⟩
  · push_cast
    exact p
  intro a b q
  push_cast at q
  calc
    _ = 25 * (2*5^k)^2 := by rw [pow_add,Nat.mul_comm 2 k,pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lower _ _ q) 2)

end Bounds.Signed
