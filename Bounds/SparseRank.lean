import Bounds.SparseEntropy
import Bounds.LadderRatioStride
import Bounds.Entropy

/-! A necessary low-rank configuration for long sparse expansions.
There are many exact runs, and the short relations on the whole set
have small rational codimension even after more samples are removed. -/
namespace Bounds.Entropy
open Finset Module

variable {J K L x y a B G s M D : ℕ}

/-- Uniform sparse arithmetic dichotomy. The same stride works for every
expansion at the prescribed scale. All sufficiently dense subsets of the
resulting samples satisfy the given rank bound. -/
theorem sparse_rank (hD : 10^10 ≤ D) (hG : D^20 ≤ G)
    (hL : 500*G ≤ L) (hL' : L ≤ G*D) :
    ∃ v t : ℕ, 1000*G ≤ v ∧ v ≤ 2000*G ∧
      1 ≤ (3:ℚ)^t / 2^v ∧ (3:ℚ)^t / 2^v ≤ 3 ∧
      ∀ {J K x y a B s M : ℕ}, 0 < s → M ≤ G → J ≤ 2^G → K ≤ 2^G →
        10000*(J+1)*s*G + 2000*M*G ≤ B → 2^L ≤ x → x ≤ 2^(L+1) →
        SparseEq J K L x y a B →
        ∃ (T : ℚ) (U : Finset ℕ) (W : ℕ → ℤ),
          2^(L-300*G) ≤ T ∧ T ≤ 2^(L-300*G+1) ∧ U ⊆ range M ∧ s*(M-U.card) ≤ M ∧
          (∀ i ∈ U, |(W i:ℚ) - T*((3:ℚ)^t / 2^v)^i| * 2^(100*G) ≤ 1) ∧
          (∀ i ∈ U, i+1 ∈ U → (W (i+1):ℚ) = (3:ℚ)^t / 2^v * W i) ∧
          ∀ V ⊆ U, ∀ z : ℕ, 0 < z → D^10*z ≤ M → z*(M-V.card) ≤ M →
            finrank ℚ (S V W (10*G)) * z ≤ 2*D + 20*z := by
  have h₀ : 0 < D := by omega
  have h₁ : D ≤ G :=
    (by simpa using (Nat.pow_le_pow_right h₀ (by decide : 1 ≤ 20)) : D ≤ D^20).trans hG
  obtain ⟨v,t,hv,hv',hr,hr',spread⟩ :=
    Ratio.stride_spread (L:=L-300*G) hD hG (by omega) (by omega)
  refine ⟨v,t,hv,hv',hr,hr',?_⟩
  intro J K x y a B s M hs hm hJ hK hB hx hx' he
  obtain ⟨T,U,W,ht,ht',hu,hu',hw,heq⟩ :=
    sampled (by omega) hs hm hL hJ hK hv' (t:=t) rfl hr hr' hB hx hx' he
  refine ⟨T,U,W,ht,ht',hu,hu',hw,heq,?_⟩
  intro V hV z hz hM hZ
  have h := compression (by omega) hz (lt_of_lt_of_le (by positivity) hM) hM hm
    hr hr' ht ht' (hV.trans hu) hZ (fun i hi => hw i (hV hi)) spread
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < G)
  linarith only [h,hL',Nat.sub_le L (300*G)]

end Bounds.Entropy
