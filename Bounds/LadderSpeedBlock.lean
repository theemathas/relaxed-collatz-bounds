import Bounds.LadderSpeedCost
import Bounds.LadderSpeedSegments

/-! An explicit finite test that certifies a lower speed bound. -/

noncomputable section
namespace Bounds.Speed.Certificate
open Density Finset

variable {c : ℝ} {B C H W i u D m : ℕ}

def Limit (c : ℝ) (B C H : ℕ) : Prop :=
  let W := width B C
  mass (2^(W*H)) (Window (1/c) H (W*H)) * (2*H) * 2^cost B (W+C) ≤ (2:ℝ)^(W*H)

private theorem within (hc : 2 ≤ c) (hC : c ≤ C) {r : ℕ} (hr : r < H) :
    mark c (i*H) (u*H+r) + W*H ≤ mark c (i*H) (u*H)+(W+C)*H := by
  have := mark_upper_add hc hC (i*H) (u*H) hr.le
  rw [Nat.add_mul W]
  omega

private theorem seen_mod (hc : 2 ≤ c) (hC : c ≤ C) (i u x : ℕ) :
    Seen c H W i u (x%2^(mark c (i*H) (u*H)+(W+C)*H)) ↔ Seen c H W i u x := by
  unfold Seen
  refine exists_congr (fun r => and_congr_right fun hr => ?_)
  refine exists_congr (fun l => and_congr_right fun _ => ?_)
  exact window_mod ((read_mod _ _ (within hc hC hr)).add_right l)

private theorem seen_mass (hc : 2 ≤ c) (hC : c ≤ C) (hH : 0 < H)
    (h : Limit c B C H) (i u x : ℕ) :
    let W := width B C
    mass (2^((W+C)*H))
      (fun y => Seen c H W i u (x+2^(mark c (i*H) (u*H))*y)) ≤
        (2:ℝ)^((W+C)*H) * (1/2^cost B (W+C)) := by
  let W := width B C
  let n := (W+C)*H
  let b := mark c (i*H) (u*H)
  let J := cost B (W+C)
  let ε := (1:ℝ)/2^J/(2*H)
  have hw : mass (2^(W*H)) (Window (1/c) H (W*H)) ≤ (2:ℝ)^(W*H)*ε := by
    unfold Limit at h
    unfold ε J W
    field_simp
    dsimp only at h
    linarith only [h]
  let Q := fun r l y =>
    Window (1/c) H (W*H)
      (read (u*H+r) (mark c (i*H) (u*H+r)) (x+2^b*y)+l)
  have hp : ∀ z, Window (1/c) H (W*H) (z % 2^(W*H)) ↔
      Window (1/c) H (W*H) z := fun z => window_mod (Nat.mod_mod _ _)
  have h₁ (r : ℕ) (hr : r < H) (l : ℕ) :
      mass (2^n) (Q r l) ≤ (2:ℝ)^n * ε :=
    pull hp hw x (u*H+r) l (mark_mono hc le_rfl (Nat.le_add_right ..)) (within hc hC hr)
  have h₂ (r : ℕ) (hr : r < H) :
      mass (2^n) (fun y => ∃ l < 2, Q r l y) ≤ (2:ℝ) * (2^n*ε) := by
    simpa using mass_bind (H:=2) (P:=fun y => ∃ l < 2, Q r l y) (Q r)
      (fun _ _ hy => hy) (fun l _ => h₁ r hr l)
  refine le_trans (mass_bind (fun r y => ∃ l < 2, Q r l y) (fun _ _ hy => hy) h₂) ?_
  change (H:ℝ)*(2*(2^n*ε)) ≤ 2^n*(1/2^J)
  unfold ε
  field_simp
  exact le_rfl

theorem seen_bound (hc : 2 ≤ c) (hC : c ≤ C) (hH : 0 < H)
    (h : Limit c B C H)
    (hD : mark c (m*H) (B*m*H)+(width B C+C)*H ≤ D) :
    mass (2^D) (Many B 2 m (Seen c H (width B C))) ≤ (2:ℝ)^D*(1/2^m) := by
  let d := width B C+C
  let lo := fun i u => mark c (i*H) (u*H)
  have hd : 0 < d := by unfold d width; omega
  apply many_bound (w:=d*H) hd _ lo _ _ (seen_mod hc hC) (seen_mass hc hC hH h)
  · intro i hi u hu
    have hl := mark_mono hc (Nat.mul_le_mul_right H hi.le) (Nat.mul_le_mul_right H hu)
    exact (Nat.add_le_add_right hl _).trans hD
  · intro i j u v hij huv
    refine le_trans ?_ (mark_mono hc (Nat.mul_le_mul_right H hij) (Nat.mul_le_mul_right H huv))
    unfold lo mark
    rw [Nat.add_mul i]
    omega

end Bounds.Speed.Certificate
