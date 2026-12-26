import Bounds.LadderTaoCoeff

/-!
# Ternary residue of a word
-/

noncomputable section
namespace Bounds.Tao
open Finset

def res (r b : ℕ) (w : Word) : ℕ :=
  ((i2 r ^ b * value w) % (3:ℤ)^r).toNat

theorem res_lt (r b : ℕ) (w : Word) : res r b w < 3^r := by
  rw [res,←Int.ofNat_lt,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  push_cast
  exact Int.emod_lt_of_pos _ (by positivity)

theorem res_inv (r b : ℕ) (w : Word) :
    (res r b w:ℤ) ≡ i2 r^b * value w [ZMOD 3^r] := by
  rw [res,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact Int.mod_modEq ..

theorem res_mod (r b : ℕ) (w : Word) :
    2^b * res r b w ≡ value w [MOD 3^r] := by
  rw [← Int.natCast_modEq_iff]
  push_cast
  apply ((res_inv r b w).mul_left _).trans
  rw [←mul_assoc]
  simpa using (i2_norm r b).mul_right (value w)

theorem res_iff {r b x : ℕ} {w : Word} :
    x ≡ res r b w [MOD 3^r] ↔ 2^b*x ≡ value w [MOD 3^r] := by
  exact ⟨fun h => (h.mul_left _).trans (res_mod ..),fun h =>
    Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow r b)
      (h.trans (res_mod ..).symm)⟩

def Joint : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (b d m : ℕ), 1 ≤ d → 9*d ≤ m →
    ∀ g : ℕ → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
      (∑ s ∈ range (b+1), ((words s d).card:ℝ) / 2^s *
        ((∑ w ∈ words (b-s) m, (∑ j ∈ range (3^d),
          g (res m (b-s) w + 3^m*j))/3^d)/2^(b-s))) ≤
        (∑ w ∈ words b (d+m), g (res (d+m) b w))/2^b + C/(m:ℝ)^A

end Bounds.Tao
