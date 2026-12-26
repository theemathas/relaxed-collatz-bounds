import Bounds.BasinDensity
import Bounds.CouplingBasic

/-! Exact residue counts in an initial interval, and periodicity of
the ordinary and compressed parity observations. -/
noncomputable section
namespace Bounds.Basin
open Real Finset Density
open scoped Classical

def length (N m r : ℕ) :=
  if m*(N/m)+r < N then N/m+1 else N/m

variable {m r i N b : ℕ}

theorem length_floor (N m r : ℕ) : N/m ≤ length N m r := by unfold length;split <;> omega

private theorem length_iff (hm : 0<m) (hr : r<m) :
    i < length N m r ↔ m*i+r<N := by
  unfold length
  rcases lt_trichotomy i (N/m) with h|h|h
  · have hh := (Nat.mul_le_mul_left m (show i+1 ≤ N/m from h)).trans (Nat.mul_div_le N m)
    rw [mul_add,mul_one] at hh
    split <;> omega
  · subst i
    split <;> omega
  have hh := (Nat.lt_mul_div_succ N hm).trans_le
    (Nat.mul_le_mul_left m (show N/m+1 ≤ i from h))
  split <;> omega

theorem split_classes (hm : 0<m) (N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range N, f i =
      ∑ r ∈ range m, ∑ j ∈ range (length N m r), f (m*j+r) := by
  have h (i : ℕ) : f i = ∑ r ∈ range m, if i%m = r then f i else 0 := by
    simp [Nat.mod_lt i hm]
  rw [sum_congr rfl (fun i _ => h i),sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [←sum_filter]
  have he : (range N).filter (fun x => x%m=r) =
      (range (length N m r)).image (fun j => m*j+r) := by
    ext i
    rw [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hn,hj⟩
      have hi : m*(i/m)+r=i := by rw [←hj,add_comm,Nat.mod_add_div]
      exact ⟨i/m,mem_range.mpr ((length_iff hm (mem_range.mp hr)).mpr (by rw [hi];exact hn)),hi⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨(length_iff hm (mem_range.mp hr)).mp (mem_range.mp hj),by
      rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hr)]⟩
  rw [he,sum_image]
  exact fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)

def parities (f : ℕ → ℕ) (b x : ℕ) : Fin b → ℕ := fun i => f^[i.val] x % 2

private theorem shift_prefix (f : ℕ → ℕ)
    (hf : ∀ x u z : ℕ, ∃ y, f (x+2*(u*z)) = f x+u*y)
    (x i z : ℕ) : f^[i] (x+2^(i+1)*z)%2=f^[i] x%2 := by
  induction i generalizing x z with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,pow_succ' 2 (i+1),mul_assoc]
    obtain ⟨y,h⟩ := hf x (2^(i+1)) z
    rw [h]
    exact ih _ _

theorem period (f : ℕ → ℕ)
    (hf : ∀ x u z : ℕ, ∃ y, f (x+2*(u*z)) = f x+u*y)
    (hm : 2^b ∣ m) (x : ℕ) : parities f b x = parities f b (x%m) := by
  funext i
  obtain ⟨z,hz⟩ := (pow_dvd_pow (2:ℕ) i.isLt).trans hm
  have h := shift_prefix f hf (x%m) i.val (z*(x/m))
  rw [←mul_assoc,←hz,Nat.mod_add_div] at h
  exact h

theorem ordinary_period (hm : 2^b ∣ m) (x : ℕ) :
    parities Prefix.ordinary b x = parities Prefix.ordinary b (x%m) := by
  apply period _ _ hm
  intro x u z
  unfold Prefix.ordinary
  rw [Nat.add_mul_mod_self_left]
  split
  · exact ⟨z,by omega⟩
  exact ⟨6*z,by ring⟩

theorem shortcut_period (hm : 2^b ∣ m) (x : ℕ) :
    parities Coupling.move b x = parities Coupling.move b (x%m) := by
  apply period _ _ hm
  intro x u z
  exact ⟨3^(x%2)*z,by rw [Coupling.move_shift];ring⟩

end Bounds.Basin
