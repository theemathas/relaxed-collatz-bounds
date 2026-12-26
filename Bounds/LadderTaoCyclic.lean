import Bounds.LadderTaoGlue

/-!
# Uniformly extending the terminal trit residue
-/

noncomputable section
namespace Bounds.Tao
open Finset

variable {b d m s : ℕ} {v w : Word}

def orbit (d m : ℕ) (g : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range (3^d), g ((k + 3^m*j) % (3^(d+m)))

theorem rotate {M : ℕ} (hm : 0 < M) (q : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range M, f ((j+q)%M) = ∑ j ∈ range M, f j := by
  let h (j : ℕ) := (j+q)%M
  have hm' : (range M).image h ⊆ range M :=
    image_subset_iff.mpr fun j _ => mem_range.mpr (Nat.mod_lt _ hm)
  have hi : Set.InjOn h (range M : Set ℕ) := by
    intro i hi j hj he
    have ht := Nat.ModEq.add_right_cancel' q (show i+q ≡ j+q [MOD M] from he)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using ht
  have hh := eq_of_subset_of_card_le hm' (card_image_of_injOn hi).ge
  exact (sum_image (f:=f) hi).symm.trans (by rw [hh])

theorem orbit_eq {x y : ℕ} (h : x ≡ y [MOD 3^m]) (hy : y<3^m) (d : ℕ)
    (g : ℕ → ℝ) :
    orbit d m g x = ∑ j ∈ range (3^d), g (y + 3^m*j) := by
  let q := x/3^m
  have he : x = y+3^m*q := by
    have hh : x % 3^m = y := by rw [h,Nat.mod_eq_of_lt hy]
    simpa only [hh] using (Nat.mod_add_div x (3^m)).symm
  unfold orbit
  rw [←rotate (by positivity : 0 < (3:ℕ)^d) q (fun j => g (y+3^m*j))]
  refine sum_congr rfl fun j _ => congrArg g ?_
  have hj := Nat.mod_lt (j+q) (by positivity : 0 < (3:ℕ)^d)
  have hs : y+3^m*((j+q)%3^d) < 3^(d+m) := by
    rw [Nat.add_comm d,pow_add]
    have ht := Nat.mul_le_mul_left (3^m) hj
    rw [Nat.mul_succ] at ht
    omega
  have hu : x+3^m*j ≡ y+3^m*((j+q)%3^d) [MOD 3^(d+m)] := by
    rw [he,show y+3^m*q+3^m*j=y+3^m*(j+q) by ring,Nat.add_comm d,pow_add]
    exact ((Nat.mod_modEq (j+q) (3^d)).symm.mul_left' (3^m)).add_left y
  exact (show (x+3^m*j)%3^(d+m)=(y+3^m*((j+q)%3^d))%3^(d+m) from hu).trans
    (Nat.mod_eq_of_lt hs)

theorem res_glue (hs : s ≤ b) (hw : w ∈ words s d) (hv : v ∈ words (b-s) m) :
    res (d+m) b (glue s w v) ≡ res m (b-s) v [MOD 3^m] := by
  rw [res_iff]
  have h := (res_mod (d+m) b (glue s w v)).of_dvd
    (pow_dvd_pow 3 (show m ≤ d+m by omega))
  rw [value_glue (mem_words.mp hw).1,(mem_words.mp hv).2.1] at h
  have he : 2^b * res (d+m) b (glue s w v) ≡ 2^s*value v [MOD 3^m] :=
    h.trans (by simp [Nat.ModEq,Nat.add_mod])
  have h₁ : 2^b=(2:ℕ)^s*2^(b-s) := by rw [←pow_add,Nat.add_sub_of_le hs]
  rw [h₁,mul_assoc] at he
  exact Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow m s) he

end Bounds.Tao
