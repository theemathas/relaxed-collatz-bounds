import Bounds.LadderPriceCost
import Bounds.LadderPriceSegments

/-! A finite window count sufficient to rule out many cheap tests. -/

noncomputable section
namespace Bounds.Price.Certificate
open Density Finset
open Speed (pull read_mod read)

variable {t c : ℝ} {B C H W i u v r s D m : ℕ}

def Limit (t c : ℝ) (B C H : ℕ) : Prop :=
  let W := width B C
  mass (2^(W*H)) (Window t (1/c) H (W*H)) * (2*H*H) * 2^cost B (W+C) ≤ (2:ℝ)^(W*H)

def lo (t c : ℝ) (H i u v : ℕ) := i*H+ticks t c (u*H) (v*H)

private theorem within (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C)
    (hr : r < H) (hs : s < H) :
    i*H+ticks t c (u*H+r) (v*H+s) + W*H ≤ lo t c H i u v+(W+C)*H := by
  have := ticks_extra ht hc hC (Nat.add_le_add_left hr.le (u*H)) (Nat.add_le_add_left hs.le (v*H))
  unfold lo
  rw [Nat.add_mul W]
  omega

private theorem seen_mod (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C) (i u v x : ℕ) :
    Seen t c H W i u v (x%2^(lo t c H i u v+(W+C)*H)) ↔ Seen t c H W i u v x := by
  unfold Seen
  refine exists_congr (fun r => and_congr_right fun hr => ?_)
  refine exists_congr (fun s => and_congr_right fun hs => ?_)
  refine exists_congr (fun l => and_congr_right fun _ => ?_)
  exact window_mod ht ((read_mod _ _ (within ht hc hC hr hs)).add_right l)

private theorem seen_mass (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C) (hH : 0 < H)
    (h : Limit t c B C H) (i u v x : ℕ) :
    let W := width B C
    mass (2^((W+C)*H))
      (fun y => Seen t c H W i u v (x+2^(lo t c H i u v)*y)) ≤
        (2:ℝ)^((W+C)*H) * (1/2^cost B (W+C)) := by
  let W := width B C
  let n := (W+C)*H
  let b := lo t c H i u v
  let J := cost B (W+C)
  let ε := (1:ℝ)/2^J/(2*H*H)
  have hw : mass (2^(W*H)) (Window t (1/c) H (W*H)) ≤ (2:ℝ)^(W*H)*ε := by
    unfold Limit at h
    unfold ε J W
    field_simp
    dsimp only at h
    linarith only [h]
  let Q := fun r s l y =>
    Window t (1/c) H (W*H)
      (read (u*H+r) (i*H+ticks t c (u*H+r) (v*H+s)) (x+2^b*y)+l)
  have hp : ∀ z, Window t (1/c) H (W*H) (z % 2^(W*H)) ↔
      Window t (1/c) H (W*H) z := fun z => window_mod ht (Nat.mod_mod _ _)
  have h₁ (r : ℕ) (hr : r < H) (s : ℕ) (hs : s < H) (l : ℕ) :
      mass (2^n) (Q r s l) ≤ (2:ℝ)^n * ε :=
    pull hp hw x (u*H+r) l
      (Nat.add_le_add_left (ticks_mono ht hc (Nat.le_add_right ..) (Nat.le_add_right ..)) _)
      (within ht hc hC hr hs)
  have h₂ (r : ℕ) (hr : r < H) (s : ℕ) (hs : s < H) :
      mass (2^n) (fun y => ∃ l < 2, Q r s l y) ≤ (2:ℝ) * (2^n*ε) := by
    simpa using mass_bind (H:=2) (P:=fun y => ∃ l < 2, Q r s l y) (Q r s)
      (fun _ _ hy => hy) (fun l _ => h₁ r hr s hs l)
  have h₃ (r : ℕ) (hr : r < H) :
      mass (2^n) (fun y => ∃ s < H, ∃ l < 2, Q r s l y) ≤ (H:ℝ) * (2*(2^n*ε)) :=
    mass_bind (fun s y => ∃ l < 2, Q r s l y) (fun _ _ hy => hy) (h₂ r hr)
  refine le_trans (mass_bind (fun r y => ∃ s < H, ∃ l < 2, Q r s l y) (fun _ _ hy => hy) h₃) ?_
  change (H:ℝ)*(H*(2*(2^n*ε))) ≤ 2^n*(1/2^J)
  unfold ε
  field_simp
  exact le_rfl

theorem seen_bound (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C) (hH : 0 < H)
    (h : Limit t c B C H)
    (hD : lo t c H m (B*m) (B*m)+(width B C+C)*H ≤ D) :
    mass (2^D) (Many B 2 m (Seen t c H (width B C))) ≤ (2:ℝ)^D*(1/2^m) := by
  let d := width B C+C
  have hd : 0 < d := by unfold d width; omega
  apply many_bound (w:=d*H) hd _ (lo t c H) _ _ (seen_mod ht hc hC) (seen_mass ht hc hC hH h)
  · intro i hi u hu v hv
    have hl := Nat.add_le_add (Nat.mul_le_mul_right H hi.le)
      (ticks_mono ht hc (Nat.mul_le_mul_right H hu) (Nat.mul_le_mul_right H hv))
    exact (Nat.add_le_add_right hl _).trans hD
  · intro i j u v a b hij huv hab
    have h₁ := Nat.mul_le_mul_right H hij
    rw [Nat.add_mul] at h₁
    have h₂ := ticks_mono ht hc (Nat.mul_le_mul_right H huv) (Nat.mul_le_mul_right H hab)
    unfold lo
    omega

end Bounds.Price.Certificate
