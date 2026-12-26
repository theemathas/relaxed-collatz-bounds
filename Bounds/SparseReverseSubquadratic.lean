import Bounds.SparseReverseCost
import Bounds.Subquadratic

/-!
Reverse subquadratic paths by the same exceptional bit lengths as in the
forward bound. An expensive reverse block x → y now charges the bit
length of its smaller endpoint x. At the next reverse block this length
cannot be charged again.
-/

namespace Bounds
open RelaxedCollatz

namespace Sparse.Reverse
open Compression Finset

/-- A shift by one in the accounting only. This lets a block ending at
height y pay from a bit length strictly below that of y. -/
noncomputable def marked (J R L : ℕ) := (bad J (2^R) L).image Nat.succ

theorem amortize {m J R : ℕ} (hm : 0 < m) (blk : Profile m J R)
    (L y : ℕ) (hr : R ≤ L) (hy : y%3 ≠ 0) (hL : Nat.log 2 y < L) :
    m*reverseTau y ≤
      (9 * Nat.log 2 y + m*R * (used (marked J R L) (Nat.log 2 y) + 1)) * L := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have le : Nat.log 2 y ≤ L-1 := by omega
    rcases blk (L-1) y hy le with p|⟨x,a,b,hx,p,hg,_,hab,hn,exp⟩
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at p
      apply (Nat.mul_le_mul_left m (reverseTau_le p)).trans
      rw [← Nat.mul_assoc,Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    have hk : R*(L-1+1) ≤ 2^R*(L-1+1) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have eq := exp.sparseEq (by positivity) hk
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at hn hk
    have hd := log_drop (show 0 < x by omega) hg
    have hxy : x < y := by
      by_contra! h
      have := Nat.log_mono_right (b:=2) h
      omega
    have hpre := ih x hxy hx (by omega)
    apply (Nat.mul_le_mul_left m (reverseTau_path hx p)).trans
    rw [Nat.mul_add]
    by_cases hb : b < 4*L
    · have h1 := Nat.mul_le_mul_left m (show a+b ≤ 9*L by omega)
      have h2 := Nat.mul_le_mul_left (m*R) (used_mono (B:=marked J R L)
        (show Nat.log 2 x ≤ Nat.log 2 y by omega))
      apply (Nat.add_le_add h1 hpre).trans
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      apply Nat.mul_le_mul_right
      simp only [Nat.mul_succ,Nat.mul_comm m 9]
      omega
    · have mem : Nat.log 2 x ∈ bad J (2^R) L :=
        mem_bad.mpr ⟨by omega,x,y,a,b,by omega,rfl,by omega,by omega,eq⟩
      have mem' : (Nat.log 2 x).succ ∈ marked J R L := mem_image_of_mem _ mem
      have h2 := Nat.mul_le_mul_left (m*R)
        ((used_strict (Nat.lt_succ_self _) mem').trans_le
          (used_mono (show (Nat.log 2 x).succ ≤ Nat.log 2 y by omega)))
      apply (Nat.add_le_add (Nat.mul_le_mul_left m hn) hpre).trans
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      apply Nat.mul_le_mul_right
      simp only [Nat.mul_succ] at h2 ⊢
      omega

theorem inverse_uniform {m : ℕ} (hm : 0 < m) :
    ∃ N : ℕ, ∀ L y : ℕ, N ≤ L → y%3 ≠ 0 → Nat.log 2 y < L →
      m*reverseTau y ≤ (11*L)*L := by
  obtain ⟨c,hc,p⟩ := reverseProfiles
  obtain ⟨J,_,_,h⟩ := p m
  let R := c*(m+1)
  have hr : 0 < R := by unfold R; positivity
  refine ⟨max (m*R) (cutoff J (2^R+1) (m*R)),?_⟩
  intro L y hN hy hL
  obtain ⟨hmR,hl⟩ := max_le_iff.mp hN
  have t := amortize hm h L y ((Nat.le_mul_of_pos_left R hm).trans hmR) hy hL
  have hc' := few_scales (Nat.mul_pos hm hr) hl
  have hb : m*R * used (marked J R L) (Nat.log 2 y) ≤ L := by
    apply le_trans _ hc'
    apply Nat.mul_le_mul_left
    exact (card_filter_le ..).trans card_image_le
  apply t.trans
  apply Nat.mul_le_mul_right
  change 9 * Nat.log 2 y + m*R * (used (marked J R L) (Nat.log 2 y) + 1) ≤ 11*L
  rw [Nat.mul_succ]
  omega

theorem forward_uniform {m : ℕ} (hm : 0 < m) :
    ∃ N : ℕ, ∀ L x : ℕ, N ≤ L → 0 < x → Nat.log 2 x < L →
      m*tau x ≤ (10*L)*L := by
  obtain ⟨J,K,hk,h⟩ := sparseBlocks m
  refine ⟨max (m*K) (cutoff J (K+1) (m*K)),?_⟩
  intro L x hN hx hL
  obtain ⟨hmK,hl⟩ := max_le_iff.mp hN
  have hc := few_scales (Nat.mul_pos hm hk) hl
  have hb : m*K * used (bad J K L) (Nat.log 2 x) ≤ L :=
    (Nat.mul_le_mul_left (m*K) (card_filter_le ..)).trans hc
  obtain ⟨_,_,p,hp⟩ := Compression.amortize hm h L x hx hL
  apply ((Nat.mul_le_mul_left m (tau_le hx (runs_steps p hx))).trans hp).trans
  exact Nat.mul_le_mul_right _ (by rw [Nat.mul_succ]; omega)

end Sparse.Reverse

/-- Uniform in both endpoints, counting U and D separately. -/
theorem all_pairs_subquadratic :
    ∀ d : ℕ, ∃ L₀ : ℕ, ∀ L x y : ℕ, L₀ ≤ L → 0 < x → y%3 ≠ 0 →
      Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      ∃ a b : ℕ, Runs x a b y ∧ d*(a+b) ≤ L^2 := by
  intro d
  let m := 84*(d+1)
  have hm : 0 < m := by unfold m; omega
  obtain ⟨N,hN⟩ := Sparse.Reverse.forward_uniform hm
  obtain ⟨M,hM⟩ := Sparse.Reverse.inverse_uniform hm
  refine ⟨N+M+1,?_⟩
  intro L x y hl hx hy h1 h2
  have f := hN (L+1) x (by omega) hx (by omega)
  have g := hM (L+1) y (by omega) hy (by omega)
  obtain ⟨a,b,p,hp⟩ := pair_path hx hy
  refine ⟨a,b,p,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<84)
  have hu : L+1 ≤ 2*L := by omega
  calc
    _ = (84*d)*(a+b) := by rw [Nat.mul_assoc]
    _ ≤ m*(tau x + reverseTau y) := Nat.mul_le_mul (by unfold m; omega) hp
    _ ≤ 10*(L+1)*(L+1)+11*(L+1)*(L+1) := by rw [Nat.mul_add]; exact Nat.add_le_add f g
    _ = (21*(L+1))*(L+1) := by ring
    _ ≤ (21*(2*L))*(2*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hu
    _ = _ := by ring

theorem reverseTau_subquadratic :
    ∀ d : ℕ, ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y → y%3 ≠ 0 →
      d*reverseTau y ≤ (Nat.log 2 y)^2 := by
  intro d
  obtain ⟨L,hL⟩ := all_pairs_subquadratic d
  refine ⟨2^L,?_⟩
  intro y hy hu
  obtain ⟨a,b,p,h⟩ := hL (Nat.log 2 y) 1 y (Nat.le_log_of_pow_le (by decide) hy)
    (by decide) hu (by simp) le_rfl
  exact (Nat.mul_le_mul_left d (reverseTau_le (n:=a+b) ⟨a,b,p,le_rfl⟩)).trans h

end Bounds
