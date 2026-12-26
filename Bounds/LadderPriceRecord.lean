import Bounds.SpeedRecord
import Bounds.PriceMeanDef

/-! Tilted first passages tracking both ups and exceptions. -/

noncomputable section
namespace Bounds.Price

def ticks (t c : ℝ) (a e : ℕ) := ⌈c*((a:ℝ)+t*e)⌉₊

structure Marks (t c : ℝ) (x a m : ℕ) (f g : ℕ → ℕ) : Prop where
  mono : Monotone f
  le : ∀ i, f i ≤ a
  gm : Monotone g
  gl : ∀ i, g i ≤ f i
  lip : ∀ {i j}, i ≤ j → g j-g i ≤ f j-f i
  pure : ∀ i h, i+h ≤ m → f (i+h) = f i →
    ∃ l : ℕ, l ≤ 4 ∧ 2^h ∣ (3^(f i)*x/2^(i+ticks t c (f i) (g i)) + l)
  join : ∀ i j u, i < j → j ≤ m → 20 ≤ i → f i < f (i+1) → u+14 ≤ f i →
    let b := i+ticks t c (f i) (g i) - Speed.waitUp (f i-u)
    ∃ z l h : ℕ, l ≤ 1000 ∧ h ≤ 1000 ∧ z+h = 3^u*x/2^b + l ∧
      A t (j+ticks t c (f j) (g j)-b) z ≤
        ((f j-u:ℕ):ℝ) + t*((g j-g i+(f i-u)+1:ℕ):ℝ)

end Bounds.Price
