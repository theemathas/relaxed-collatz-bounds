import Bounds.EntropyExtraPair
import Bounds.ExtraFrame
import Bounds.LadderTaoHigh

/-! Extending the paired Fourier argument to the larger character
modulus, conditional on decay for an envelope with missing trits. -/

noncomputable section
namespace Bounds.Tao
open Finset

namespace ExtraCoeffs

def padded (e B r : ℕ) (k : ℤ) : ℝ := if r ≤ e+1 then 1 else mass e B (r-e) k

theorem mass_pad (e B r : ℕ) (k : ℤ) : mass e B r k ≤ padded e B (e+r) k := by
  unfold padded
  rw [Nat.add_sub_cancel_left]
  split
  · exact mass_bound ..
  exact le_rfl

theorem mass_loose (e B : ℕ) : Loose e (padded e B) := by
  constructor
  · intro r k
    unfold padded
    split
    · exact ⟨zero_le_one,le_rfl⟩
    exact ⟨mass_nonneg ..,mass_bound ..⟩
  · intro r h k
    exact if_pos h
  · intro r k l h
    unfold padded
    split
    · rfl
    have h' : k ≡ l [ZMOD 3^(e+(r-e))] := by rwa [Nat.add_sub_of_le (by omega : e ≤ r)]
    simp only [mass,coeff_eq _ h']
  intro r k a hr ha
  obtain ⟨s,rfl⟩ : ∃ s, r = e+(s+2) := ⟨r-(e+2),by omega⟩
  rw [padded,if_neg (by omega),Nat.add_sub_cancel_left,
    show e+(s+2)-1=e+(s+1) by omega,show e+(s+2)-2=e+s by omega]
  apply (mass_step (e:=e) (r:=s) B ha).trans
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add (mass_pad ..)
      (mul_le_mul_of_nonneg_left (mass_pad ..)
        (mul_nonneg (by norm_num) (charge_bound ..).1))) (mass_pad ..)) (by norm_num)

theorem raw_eq (e b r : ℕ) (k : ℤ) :
    (∑ w ∈ words b r, χ (e+r) (k*value w)) = 2^b*coeff e b r (2^b*k) := by
  rw [coeff,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))]
  refine sum_congr rfl fun w _ => χ_eq ?_
  rw [←mul_assoc (i2 (e+r)^b),mul_comm (i2 (e+r)^b)]
  simpa only [one_mul] using (((i2_norm (e+r) b).symm.mul_right k).mul_right (value w))

variable {e : ℕ}

def lifted (e : ℕ) (F : ℕ → ℤ → ℝ) (d r : ℕ) (k : ℤ) : ℝ :=
  if r ≤ e+1 then 1 else F (d+r) (3^d*k)

theorem lifted_le {F} (h : Loose e F) (d r : ℕ) (k : ℤ) :
    F (d+r) (3^d*k) ≤ lifted e F d r k := by
  unfold lifted
  split
  · exact (h.range ..).2
  exact le_rfl

theorem lifted_loose {F} (h : Loose e F) (d : ℕ) : Loose e (lifted e F d) := by
  constructor
  · intro r k
    unfold lifted
    split
    · exact ⟨zero_le_one,le_rfl⟩
    exact h.range ..
  · intro r hr k; exact if_pos hr
  · intro r k l he
    have he' : 3^d*k ≡ 3^d*l [ZMOD 3^(d+r)] := by rw [pow_add];exact he.mul_left'
    simp only [lifted,h.periodic he']
  intro r k a hr ha
  have ha' : 4*(3^d*a) ≡ 3^d*k [ZMOD 3^(d+r)] := by
    rw [pow_add,mul_left_comm]
    exact ha.mul_left'
  have hc : charge (d+r) (3^d*k) ≤ charge r k := by
    unfold charge
    split
    next hh => rw [if_pos (muted_down hh)]
    split <;> norm_num [atten]
  rw [lifted,if_neg (by omega)]
  apply (h.step (by omega) ha').trans
  rw [show d+r-1=d+(r-1) by omega,show d+r-2=d+(r-2) by omega]
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add (lifted_le h ..)
    (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) (lifted_le h ..)
      (h.range ..).1 (mul_nonneg (by norm_num) (charge_bound ..).1))) (lifted_le h ..))
      (by norm_num)

end ExtraCoeffs

/-- Fourier decay at modulus 3^(e+r+h) after discarding frequencies
divisible by 3^(h+1). The constant is independent of b, h and e. -/
theorem extra (hd : Decay) (A : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ (r e h b : ℕ) (k : ℤ),
      B*e ≤ r → ¬(3:ℤ)^(h+1) ∣ k →
      (r+1:ℝ)^A * ‖∑ w ∈ words b (r+h), χ (e+(r+h)) (k*value w)‖ ≤ C*2^b := by
  obtain ⟨B,hB,C,hC,hh⟩ := hd A
  refine ⟨B,hB,C,hC,?_⟩
  intro r e h b k hr hk
  obtain ⟨t,ht,a,rfl,ha⟩ := strip hk
  have hp : ¬ (3:ℤ) ∣ 2^b*a := by
    induction b with
    | zero => simpa
    | succ b ih => rw [pow_succ',mul_assoc]; omega
  let u := e+(r+h)-t
  have he : e+(r+h) = t+u := by unfold u; omega
  have hr' : r ≤ u := by unfold u; omega
  have hl := ExtraCoeffs.mass_loose e (b+1)
  have hF := hh e u _ (ExtraCoeffs.lifted_loose hl t) (hr.trans hr') _ hp
  have hb : ‖ExtraCoeffs.coeff e b (r+h) (3^t*(2^b*a))‖ ≤
      ExtraCoeffs.mass e (b+1) (r+h) (3^t*(2^b*a)) :=
    single_le_sum (f:=fun j => ‖ExtraCoeffs.coeff e j (r+h) (3^t*(2^b*a))‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega : b < b+1))
  have hb' := hb.trans (ExtraCoeffs.mass_pad ..)
  rw [he] at hb'
  have hx : (r+1:ℝ)^A ≤ (u+1:ℝ)^A :=
    pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr hr') _) _
  have hu := (mul_le_mul hx (hb'.trans (ExtraCoeffs.lifted_le hl ..))
    (norm_nonneg _) (by positivity)).trans hF
  rw [ExtraCoeffs.raw_eq,mul_left_comm ((2:ℤ)^b),norm_mul,norm_pow,Complex.norm_ofNat,
    mul_comm ((2:ℝ)^b),←mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

end Bounds.Tao
