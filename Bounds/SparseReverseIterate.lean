import Bounds.SparseReverseDescent
import Bounds.SparseIterate
import Bounds.InvQuad

/-!
Composing reverse decreases in their actual forward order. The endpoint
ratio now lies below one, so it is the reciprocal ratio bound that
accumulates. Neither the content nor the orientation of SparseEq changes.
-/

namespace Bounds.Sparse
open RelaxedCollatz

theorem Expansion.scaleDown {J K n a b M m : ℕ} {d : ℚ} (p : Expansion J K n d)
    (hab : a+b ≤ m) (hm : 0 < M) (hl : 1 ≤ M * ratio a b) (hu : ratio a b ≤ 1) :
    Expansion J (M*K) (m+n) (ratio a b*d) := by
  obtain ⟨c,i,j,h,he⟩ := p
  refine ⟨c,fun t => a+i t,fun t => b+j t,?_,?_⟩
  · intro t
    dsimp only
    obtain ⟨hc,ht,hlo,hup⟩ := h t
    have hr := ratio_pos (i t) (j t)
    rw [ratio_append]
    refine ⟨hc.trans (Nat.le_mul_of_pos_left K hm),by omega,?_,?_⟩
    · rw [Nat.cast_mul,mul_mul_mul_comm]
      exact one_le_mul_of_one_le_of_one_le hl hlo
    · have hc' : (K:ℚ) ≤ ((M*K:ℕ):ℚ) := by exact_mod_cast Nat.le_mul_of_pos_left K hm
      exact ((mul_le_of_le_one_left hr.le hu).trans hup).trans hc'
  · rw [← he,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [ratio_append]
    ring

namespace Reverse

def size := cap*cap
theorem size_pos : 0 < size := Nat.mul_pos cap_pos cap_pos
theorem cap_size : cap ≤ size := Nat.le_mul_of_pos_right cap cap_pos

def Contractions (t N y : ℕ) : Prop :=
  ∃ a b x, x%3 ≠ 0 ∧ Runs x a b y ∧ a+b ≤ t*N ∧
    2001^t*x ≤ 2000^t*y ∧ y ≤ size^t*x ∧
    1 ≤ ((size^t:ℕ):ℚ)*ratio a b ∧ ratio a b ≤ 1 ∧
    Expansion (t*140000) (size^t) (t*N) (ratio a b*y-x)

theorem Contractions.nil (N : ℕ) {y : ℕ} (hy : y%3 ≠ 0) : Contractions 0 N y := by
  refine ⟨0,0,y,hy,.nil _,by simp,by simp,by simp,by simp [ratio_zero],
    by rw [ratio_zero],?_⟩
  rw [ratio_zero,one_mul,sub_self]
  exact Expansion.zero _ _ (Nat.pow_pos size_pos)

theorem Contractions.snoc {t N x a b y : ℕ}
    (pre : Contractions t N x) (p : Runs x a b y) (hn : a+b ≤ N)
    (hy : 2001*x ≤ 2000*y) (he : y ≤ cap*x)
    (hl : 1 ≤ cap*ratio a b) (hu : ratio a b ≤ 1)
    (exp : Expansion 140000 (cap*cap) N (ratio a b*y-x)) :
    Contractions (t+1) N y := by
  obtain ⟨i,j,z,hz,q,hq,hx,hz',lo,up,e⟩ := pre
  refine ⟨i+a,j+b,z,hz,q.append p,?_,?_,?_,?_,?_,?_⟩
  · rw [Nat.succ_mul]
    omega
  · calc
      _ = 2001*(2001^t*z) := by rw [pow_succ',Nat.mul_assoc]
      _ ≤ 2001*(2000^t*x) := Nat.mul_le_mul_left _ hx
      _ = 2000^t*(2001*x) := Nat.mul_left_comm _ _ _
      _ ≤ 2000^t*(2000*y) := Nat.mul_le_mul_left _ hy
      _ = _ := by rw [pow_succ,Nat.mul_assoc]
  · rw [pow_succ',Nat.mul_assoc]
    exact he.trans (Nat.mul_le_mul cap_size hz')
  · have h : (cap:ℚ) ≤ size := by exact_mod_cast cap_size
    rw [ratio_append,pow_succ,Nat.cast_mul,mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le lo
      (hl.trans (mul_le_mul_of_nonneg_right h (ratio_pos _ _).le))
  · rw [ratio_append]
    exact (mul_le_of_le_one_left (ratio_pos _ _).le up).trans hu
  · have h := exp.scaleDown hq (Nat.pow_pos size_pos) lo up
    have hk : size^t ≤ size^t*size := Nat.le_mul_of_pos_right _ size_pos
    have e' := e.mono hk (Nat.le_add_right (t*N) N)
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul,
      show ratio (i+a) (j+b)*y-z = (ratio i j*x-z)+ratio i j*(ratio a b*y-x) by
        rw [ratio_append]; ring]
    exact e'.add h

theorem iterate_drops {K M : ℕ} (step : ∀ y : ℕ, Inverse.limit ≤ y →
    y%3 ≠ 0 → Drop y (K * Nat.log 2 y) 140000)
    (small : ∀ y : ℕ, y%3 ≠ 0 → y ≤ Inverse.limit → Within 1 y M)
    (t L y : ℕ) (hy : y%3 ≠ 0) (hl : Nat.log 2 y ≤ L) :
    Within 1 y (t*(K*L)+M) ∨ Contractions t (K*L) y := by
  induction t generalizing y with
  | zero => exact .inr (Contractions.nil _ hy)
  | succ t ih =>
    by_cases h : y ≤ Inverse.limit
    · exact .inl ((small y hy h).weaken (by omega))
    obtain ⟨a,b,x,hx,p,hn,hxy,he,lo,up,exp⟩ :=
      (step y (by omega) hy).weaken (Nat.mul_le_mul_left _ hl) le_rfl
    have post : Within x y (K*L) := ⟨a,b,p,hn⟩
    have hlog : Nat.log 2 x ≤ L := (Nat.log_mono_right (by omega : x ≤ y)).trans hl
    rcases ih x hx hlog with q | q
    · exact .inl ((q.append post).weaken (by rw [Nat.succ_mul t]; omega))
    · exact .inr (q.snoc p hn hxy he lo up exp)

theorem size_budget (m : ℕ) : size^(2000*m) ≤ 2^(1632000*m) := by
  unfold size
  rw [mul_pow,show 1632000*m = 816000*m+816000*m by omega,pow_add]
  exact Nat.mul_le_mul (cap_budget m) (cap_budget m)

end Reverse
end Bounds.Sparse
