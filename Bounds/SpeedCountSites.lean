import Bounds.SpeedCountDef

namespace Bounds.Speed
open Finset

def sites (f : ℕ → ℕ) (n i : ℕ) : Finset ℕ :=
  (Ico (i*n) ((i+1)*n)).filter (fun z => 20 ≤ z ∧ 14 ≤ f z ∧ f z < f (z+1))

end Bounds.Speed
