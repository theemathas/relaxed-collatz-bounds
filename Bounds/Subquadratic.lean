import Bounds.Exceptional
import Bounds.Length
import Bounds.SparseVerified

/-! Amortizing sparse blocks. At any scale we pay either a universal
linear cost, or the full cost charged to an exceptional bit length.
Every exceptional bit length can be used at most once. -/
namespace Bounds
open Finset RelaxedCollatz

theorem log_drop {x y m : ℕ} (hy : 0 < y) (h : 2^m*y ≤ x) :
    m + Nat.log 2 y ≤ Nat.log 2 x := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hy.ne')).trans h

theorem tau_path {x y a b : ℕ} (hx : 0 < x) (p : Runs x a b y) :
    tau x ≤ a + b + tau y := by
  obtain ⟨i,j,h,he⟩ := steps_runs (tau_attained (Within.pos (n:=a+b) ⟨_,_,p,le_rfl⟩ hx))
  have hh := tau_le hx (runs_steps (p.append h) hx)
  omega

namespace Compression

def used (B : Finset ℕ) (r : ℕ) := (B.filter (fun n => n ≤ r)).card

theorem used_mono {r s : ℕ} {B : Finset ℕ} (h : s ≤ r) :
    used B s ≤ used B r := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hi'.trans h⟩

theorem used_strict {r s : ℕ} {B : Finset ℕ} (h : s < r) (mem : r ∈ B) :
    used B s < used B r := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hi'.trans h.le⟩
  · intro hsub
    exact h.not_ge (mem_filter.mp (hsub (mem_filter.mpr ⟨mem,le_refl r⟩))).2

theorem amortize {m J K : ℕ} (hm : 0 < m) (blk : BlockAt m J K)
    (L x : ℕ) (hx : 0 < x) (hxL : Nat.log 2 x < L) :
    ∃ i j, Runs x i j 1 ∧ m*(i+j) ≤ (8 * Nat.log 2 x + m*K * (used (bad J K L) (Nat.log 2 x) + 1)) * L := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have le := show Nat.log 2 x ≤ L-1 by omega
    rcases blk (L-1) x hx le with ⟨a,b,p,hn⟩|⟨y,a,b,p,hg,hab,hn,eq⟩
    · refine ⟨a,b,p,?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at hn
      apply (Nat.mul_le_mul_left m hn).trans
      rw [← Nat.mul_assoc,Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at hn
    have hy : 0 < y := Within.pos (n:=a+b) ⟨a,b,p,le_rfl⟩ hx
    have hd := log_drop hy hg
    have hyx : y < x := by
      by_contra! h
      have := Nat.log_mono_right (b:=2) h
      omega
    obtain ⟨i,j,q,htail⟩ := ih y hyx hy (by omega)
    refine ⟨a+i,b+j,p.append q,?_⟩
    rw [show a+i+(b+j) = a+b+(i+j) by omega]
    rw [Nat.mul_add]
    by_cases hb : b < 4*L
    · have h1 := Nat.mul_le_mul_left m (show a+b ≤ 8*L by omega)
      have h2 := Nat.mul_le_mul_left (m*K) (used_mono (B:=bad J K L)
        (show Nat.log 2 y ≤ Nat.log 2 x by omega))
      apply (Nat.add_le_add h1 htail).trans
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      apply Nat.mul_le_mul_right
      simp only [Nat.mul_succ,Nat.mul_comm m 8]
      omega
    · have mem : Nat.log 2 x ∈ bad J K L :=
        mem_bad.mpr ⟨hxL,x,y,a,b,hx,rfl,by omega,by omega,eq⟩
      have h2 := Nat.mul_le_mul_left (m*K) (used_strict
        (show Nat.log 2 y < Nat.log 2 x by omega) mem)
      apply (Nat.add_le_add (Nat.mul_le_mul_left m hn) htail).trans
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      apply Nat.mul_le_mul_right
      simp only [Nat.mul_succ] at h2 ⊢
      omega

/-- Quantitative version, including all size qualifications. -/
theorem estimate {m J K x : ℕ} (hm : 0 < m) (hk : 0 < K) (blk : BlockAt m J K)
    (hx : 2 ≤ x)
    (large : max (m*K) (cutoff J (K+1) (m*K)) ≤ Nat.log 2 x + 1) :
    ∃ i j, Runs x i j 1 ∧ m*(i+j) ≤ 40 * (Nat.log 2 x)^2 := by
  let L := Nat.log 2 x+1
  obtain ⟨i,j,p,h⟩ := amortize hm blk L x (by omega) (by omega)
  obtain ⟨hK,hL⟩ := max_le_iff.mp large
  have hc := few_scales (Nat.mul_pos hm hk) hL
  have hb : m*K * used (bad J K L) (Nat.log 2 x) ≤ L :=
    (Nat.mul_le_mul_left (m*K) (card_filter_le ..)).trans hc
  have hlog := Nat.log_pos (b:=2) (by decide) hx
  have he : L ≤ 2 * Nat.log 2 x := by omega
  refine ⟨i,j,p,?_⟩
  apply h.trans
  calc
    _ ≤ (10*L)*L := Nat.mul_le_mul_right _ (by rw [Nat.mul_succ]; omega)
    _ ≤ (10*(2*Nat.log 2 x))*(2*Nat.log 2 x) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ he) he
    _ = _ := by ring

end Compression

/-- All positive integral reciprocal tolerances, with a floor logarithm.
This is the elementary little-oh formulation for total operation count. -/
def Subquadratic : Prop :=
  ∀ d : ℕ, ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → d * tau x ≤ (Nat.log 2 x)^2

theorem runs_of_sparse (h : SparseBlocks) :
    ∀ d : ℕ, ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∃ a b, Runs x a b 1 ∧ d*(a+b) ≤ (Nat.log 2 x)^2 := by
  intro d
  let m := 40*(d+1)
  obtain ⟨J,K,hk,blk⟩ := h m
  let L := max (m*K) (Compression.cutoff J (K+1) (m*K))
  refine ⟨2^L+2,?_⟩
  intro x hx
  have hl : L ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by omega)
  obtain ⟨a,b,p,he⟩ := Compression.estimate (by unfold m; omega : 0 < m) hk blk
    ((Nat.le_add_left 2 _).trans hx) (hl.trans (Nat.le_succ _))
  refine ⟨a,b,p,?_⟩
  unfold m at he
  rw [Nat.mul_assoc, Nat.succ_mul d] at he
  omega

theorem subquadratic_of_sparse (h : SparseBlocks) : Subquadratic := by
  intro d
  obtain ⟨N,hN⟩ := runs_of_sparse h d
  refine ⟨N+1,?_⟩
  intro x hx
  obtain ⟨a,b,p,hb⟩ := hN x (by omega)
  have pos : 0 < x := by omega
  exact (Nat.mul_le_mul_left d (tau_le pos (runs_steps p pos))).trans hb

/-- Every positive input has a trajectory to one of subquadratic length
in the bit length, counting single operations. -/
theorem tau_subquadratic :
    ∀ d : ℕ, ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → d * tau x ≤ (Nat.log 2 x)^2 :=
  subquadratic_of_sparse sparseBlocks

end Bounds
