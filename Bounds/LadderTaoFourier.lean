import Bounds.LadderTaoBound
import Bounds.LadderTaoPair

/-!
# Arbitrary polynomial Fourier decay, jointly with the halving count

For each possible halving count b the norm is taken separately, before
summing in b. The cutoff B is arbitrary. This is the weighted version of
the analytic input used in the Syracuse resampling argument.
-/

noncomputable section
namespace Bounds.Tao
open Finset

def padded (B r : ℕ) (k : ℤ) : ℝ := if r ≤ 1 then 1 else mass B r k

theorem mass_pad (B r : ℕ) (k : ℤ) : mass B r k ≤ padded B r k := by
  unfold padded
  split
  · exact mass_bound ..
  exact le_rfl

theorem mass_envelope (B : ℕ) : Envelope (padded B) := by
  constructor
  · intro r k
    exact ⟨(mass_nonneg ..).trans (mass_pad ..),by
      unfold padded; split; exact le_rfl; exact mass_bound ..⟩
  · intro r h k
    exact if_pos h
  · intro r k l h
    simp only [padded,mass,coeff_eq _ h]
  intro r k a hr ha
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [padded,if_neg (by omega)]
  apply (mass_step B ha).trans
  simp only [Nat.add_sub_cancel,Nat.succ_sub_one]
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add (mass_pad ..)
      (mul_le_mul_of_nonneg_left (mass_pad ..)
        (mul_nonneg (by norm_num) (charge_bound ..).1))) (mass_pad ..)) (by norm_num)

theorem fourier (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B r : ℕ) (k : ℤ), ¬ 3 ∣ k →
      (r+1:ℝ)^A * (∑ b ∈ range B, ‖coeff b r k‖) ≤ C := by
  obtain ⟨C,hC,h⟩ := envelope_bound A
  exact ⟨C,hC,fun B r k hk =>
    (mul_le_mul_of_nonneg_left (mass_pad ..) (by positivity)).trans
      (h _ (mass_envelope B) r k hk)⟩

theorem raw_eq (b r : ℕ) (k : ℤ) :
    (∑ w ∈ words b r, χ r (k*value w)) = 2^b*coeff b r (2^b*k) := by
  rw [coeff,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))]
  refine sum_congr rfl fun w _ => χ_eq ?_
  rw [←mul_assoc (i2 r^b),mul_comm (i2 r^b)]
  simpa only [one_mul] using (((i2_norm r b).symm.mul_right k).mul_right (value w))

theorem raw (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b r : ℕ) (k : ℤ), ¬ 3 ∣ k →
      (r+1:ℝ)^A * ‖∑ w ∈ words b r, χ r (k*value w)‖ ≤ C*2^b := by
  obtain ⟨C,hC,h⟩ := fourier A
  refine ⟨C,hC,?_⟩
  intro b r k hk
  have hh : ¬ (3:ℤ) ∣ 2^b*k := by
    induction b with
    | zero => simpa
    | succ b ih => rw [pow_succ',mul_assoc]; omega
  have hb : ‖coeff b r (2^b*k)‖ ≤ mass (b+1) r (2^b*k) :=
    single_le_sum (f:=fun t => ‖coeff t r (2^b*k)‖) (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega : b<b+1))
  have hu := (mul_le_mul_of_nonneg_left hb (W_pos A r).le).trans (h _ r _ hh)
  rw [raw_eq,norm_mul,norm_pow,Complex.norm_ofNat,mul_comm ((2:ℝ)^b),←mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

#print axioms fourier
#print axioms raw
end Bounds.Tao
