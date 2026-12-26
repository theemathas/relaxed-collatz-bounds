import Bounds.BasinMeanBlocks

/-!
# A contracting family of three moment bounds

The first centered absolute moment is bounded through the **upper**
part of the next fluctuation and the decrease of the mean. This
prevents a persistent gap even if the worst lower tail comparison
is a large constant.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density
open scoped Classical

def width (C : ℝ) := 100*(C+1)

structure Control (C : ℝ) (n : ℕ) (D : ℝ) : Prop where
  pos : 0 < D
  bias : gap n ≤ D
  first : loss n ≤ 10*D
  second : spread n ≤ (width C)^2*D^2

structure Params (C ε : ℝ) (L : ℕ) : Prop where
  size : 2 ≤ L
  pos : 0 < ε
  small : ε ≤ 1/4
  rel : (2*C+1)*ε ≤ 1
  scale : 2*(C+1)*(width C)^2 + 2*(10*C)^2 ≤ ε^2*L

variable {C D ε : ℝ} {n L : ℕ}

theorem params (hc : 1 ≤ C) : ∃ ε : ℝ, ∃ L : ℕ, Params C ε L := by
  let ε := 1/(4*(C+1))
  have hC : 0 < C := zero_lt_one.trans_le hc
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*(C+1)*(width C)^2 + 2*(10*C)^2)/ε^2)
  refine ⟨ε,m+2,?_⟩
  constructor
  · omega
  · exact he
  · unfold ε
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hc]
  · unfold ε
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hc]
  · push_cast
    linarith only [(div_lt_iff₀ (by positivity)).mp hm,sq_nonneg ε]

private theorem moments (hc : 1 ≤ C) (hd : Domination C)
    (hp : Params C ε L) (h : Control C n D) :
    top (L*n) (L*D) ≤ (ε*L*D)^2 ∧
    bottom (L*n) (L*(-(10*C)*D)) ≤ (ε*L*D)^2 := by
  have hs : 2*(C+1)*spread n + 2*(-(10*C)*D)^2 ≤ ε^2*L*D^2 := by
    linarith only [mul_le_mul_of_nonneg_right hp.scale (sq_nonneg D),
      mul_le_mul_of_nonneg_left h.second (show 0 ≤ C+1 by linarith)]
  have hs' : 2*(C+1)*spread n + 2*D^2 ≤ ε^2*L*D^2 := by
    have hh : 1 ≤ (10*C)^2 := one_le_pow₀ (by linarith)
    linarith only [hs,mul_le_mul_of_nonneg_right hh (sq_nonneg D)]
  have hl : -(10*C)*D ≤ gap n - C*loss n := by
    linarith only [gap_nn n,mul_le_mul_of_nonneg_left h.first (zero_le_one.trans hc)]
  rw [show (ε*L*D)^2 = L*(ε^2*L*D^2) by ring]
  exact ⟨top_bound hc hd h.bias hs' L,bottom_bound hc hd hl hs L⟩

private theorem fit_width (hc : 1 ≤ C) (he : 0 < ε) (hu : ε ≤ 1/4) :
    4*ε^2 + 2 + 2*(10*C)^2 ≤ (width C)^2*(1-ε)^2 := by
  have h₁ : ε^2 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2)
    (by linarith only [hu] : 1/2 ≤ 1-ε) 2
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  unfold width
  linarith only [h₁,hc,sq_nonneg C]

theorem contract (hc : 1 ≤ C) (hd : Domination C)
    (hp : Params C ε L) (h : Control C n D) :
    Control C (L*n) ((1-ε)*(L*D)) := by
  have hl : 0 < L := by have := hp.size;omega
  have hD := h.pos
  have he := hp.pos
  have hu := hp.small
  have hr : 0 < 1-ε := by linarith
  obtain ⟨ht,hb⟩ := moments hc hd hp h
  have hf := upper_loss (by positivity : 0 < ε*L*D)
    ((multiple L n).trans (mul_le_mul_of_nonneg_left h.bias (Nat.cast_nonneg _))) ht
  refine ⟨by positivity,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by linarith only [hc] : 0 < 1+C)
    linarith only [defect hc hd (L*n),mul_le_mul_of_nonneg_left hf (zero_le_one.trans hc),
      mul_le_mul_of_nonneg_right hp.rel (by positivity : (0:ℝ)≤L*D)]
  · linarith only [hf,gap_nn (L*n),mul_le_mul_of_nonneg_right hu
      (by positivity : (0:ℝ)≤L*D),show (0:ℝ)≤L*D by positivity]
  apply le_trans (spread_bound ht hb)
  linarith only [mul_le_mul_of_nonneg_right (fit_width hc he hu) (sq_nonneg (L*D))]

end Bounds.BasinMean
