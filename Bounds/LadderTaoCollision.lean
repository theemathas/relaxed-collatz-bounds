import Bounds.LadderTaoPrefix
import Bounds.LadderTaoEnergy

/-!
# Energy of truncated prefix values
-/

namespace Bounds.Tao
open Finset
open scoped Classical

def cut (l j P : ℕ) : Finset Word :=
  ((range l).powersetCard j).filter fun v => value v ≤ 2^l*P

def carrier (s : ℕ) (v : Word) : ℤ := 2^s*value v

variable {s l j P R : ℕ} {u v : Word}

theorem collision (s R l j P : ℕ) (x : Word) :
    ((cut l j P).filter (fun y => (3:ℤ)^R ∣ carrier s x - carrier s y)).card ≤
      2^l*P / 3^R+1 := by
  let q := (cut l j P).filter (fun y => (3:ℤ)^R ∣ carrier s x - carrier s y)
  have h (v) (hv : v ∈ q) :
      (v ⊆ range l ∧ v.card=j) ∧ value v ≤ 2^l*P ∧ value v ≡ value x [MOD 3^R] := by
    obtain ⟨h,hc⟩ := mem_filter.mp hv
    obtain ⟨h,hh⟩ := mem_filter.mp h
    refine ⟨mem_powersetCard.mp h,hh,?_⟩
    apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow R s)
    rw [←Int.natCast_modEq_iff]
    push_cast
    exact Int.modEq_iff_dvd.mpr hc
  have hm : q.image (fun v => value v/3^R) ⊆ range (2^l*P/3^R+1) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (h v hv).2.1))
  have hi : Set.InjOn (fun v => value v/3^R) (q : Set Word) := by
    intro a ha b hb he
    obtain ⟨⟨ha',ac⟩,_,hu⟩ := h a ha
    obtain ⟨⟨hb',bc⟩,_,hv⟩ := h b hb
    apply value_inj ha' hb' (ac.trans bc.symm)
    have hq : value a/3^R = value b/3^R := he
    have ht : value a % 3^R = value b % 3^R := hu.trans hv.symm
    have h₁ := Nat.mod_add_div (value a) (3^R)
    rw [ht,hq,Nat.mod_add_div] at h₁
    exact h₁.symm
  simpa only [card_image_of_injOn hi,card_range] using card_le_card hm

theorem prefix_energy (s l j P : ℕ) (hR : (3:ℕ)^R ≤ 2^l) :
    ∑ k ∈ range (modn R), ‖wave (cut l j P) (carrier s) (fun _ => 1) R k‖^2 ≤
      ((2:ℝ)^l*(P+1))^2 := by
  apply le_trans (energy (cut l j P) (carrier s) (fun _ => 1) (r:=R)
    (M:=((2^l*P/3^R+1:ℕ):ℝ)) (fun _ _ => norm_one.le) (fun x _ =>
      Nat.cast_le.mpr (collision s R l j P x)))
  have hs : (cut l j P).card ≤ 2^l := by
    rw [show 2^l=(range l).powerset.card by simp]
    apply card_le_card
    exact fun y hy => mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp hy).1).1
  have h₁ : (2^l*P/3^R+1)*3^R ≤ 2^l*(P+1) := by
    rw [Nat.succ_mul,Nat.mul_succ]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) hR
  have h₂ : (cut l j P).card ≤ 2^l*(P+1) := hs.trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [sq]
  exact_mod_cast Nat.mul_le_mul h₂ h₁

end Bounds.Tao
