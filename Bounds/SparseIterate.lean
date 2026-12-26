import Bounds.SparseDescent

/-!
Iterate sparse descents. All terms use integer coefficients. Translating
a suffix by the prefix counts adds both exponents and multiplies the
ratio by a factor at least one and at most cap per prefix descent.
-/

namespace Bounds.Sparse
open RelaxedCollatz

def Contractions (t N x : ℕ) : Prop :=
  ∃ a b y, Runs x a b y ∧ a+b ≤ t*N ∧ 2001^t*y ≤ 2000^t*x ∧
    1 ≤ ratio a b ∧ ratio a b ≤ ((cap^t:ℕ):ℚ) ∧
    Expansion (t*51000000) (cap^t) (t*N) (ratio a b*y-x)

theorem Contractions.nil (N x : ℕ) : Contractions 0 N x := by
  refine ⟨0,0,x,.nil _,by simp,by simp,by rw [ratio_zero],by simp [ratio_zero],?_⟩
  rw [ratio_zero,one_mul,sub_self]
  exact Expansion.zero _ _ (Nat.pow_pos cap_pos)

theorem Contractions.cons {t N x a b y : ℕ}
    (p : Runs x a b y) (hn : a+b ≤ N) (hy : 2001*y ≤ 2000*x)
    (hl : 1 ≤ ratio a b) (hu : ratio a b ≤ cap)
    (exp : Expansion 51000000 cap N (ratio a b*y-x)) (tail : Contractions t N y) :
    Contractions (t+1) N x := by
  obtain ⟨i,j,z,q,hq,hz,lo,up,e⟩ := tail
  refine ⟨a+i,b+j,z,p.append q,?_,?_,?_,?_,?_⟩
  · rw [Nat.succ_mul]
    omega
  · calc
      _ = 2001*(2001^t*z) := by rw [pow_succ',Nat.mul_assoc]
      _ ≤ 2001*(2000^t*y) := Nat.mul_le_mul_left _ hz
      _ = 2000^t*(2001*y) := Nat.mul_left_comm _ _ _
      _ ≤ 2000^t*(2000*x) := Nat.mul_le_mul_left _ hy
      _ = _ := by rw [pow_succ,Nat.mul_assoc]
  · rw [ratio_append]
    exact one_le_mul_of_one_le_of_one_le hl lo
  · rw [ratio_append,pow_succ',Nat.cast_mul]
    exact mul_le_mul hu up (ratio_pos i j).le (by positivity)
  · have h := e.scale hn hl hu
    have hk : cap ≤ cap*(cap^t) := Nat.le_mul_of_pos_right cap (Nat.pow_pos cap_pos)
    have p' := exp.mono hk (Nat.le_add_right N (t*N))
    rw [pow_succ',Nat.succ_mul,Nat.succ_mul,Nat.add_comm _ 51000000,Nat.add_comm _ N,
      show ratio (a+i) (b+j)*z-x = (ratio a b*y-x)+ratio a b*(ratio i j*z-y) by
        rw [ratio_append]; ring]
    exact p'.add h

theorem iterate_drops (step : ∀ x : ℕ, 50000 ≤ x →
    Drop x (11000000000 * Nat.log 2 x) 51000000)
    {M : ℕ} (small : ∀ x : ℕ, 0 < x → x ≤ 50000 → Within x 1 M)
    (t L x : ℕ) (hx : 0 < x) (hl : Nat.log 2 x ≤ L) :
    Within x 1 (t*(11000000000*L)+M) ∨ Contractions t (11000000000*L) x := by
  induction t generalizing x with
  | zero => exact .inr (Contractions.nil _ _)
  | succ t ih =>
    by_cases h : x ≤ 50000
    · exact .inl ((small x hx h).weaken (by omega))
    obtain ⟨a,b,y,p,hn,hy,lo,up,exp⟩ :=
      (step x (by omega)).weaken (Nat.mul_le_mul_left _ hl) le_rfl
    have pre : Within x y (11000000000*L) := ⟨a,b,p,hn⟩
    have hlog : Nat.log 2 y ≤ L := (Nat.log_mono_right (by omega : y ≤ x)).trans hl
    rcases ih y (pre.pos hx) hlog with q | q
    · exact .inl ((pre.append q).weaken (by rw [Nat.succ_mul t]; omega))
    · exact .inr (Contractions.cons p hn hy lo up exp q)

/-- A Bernoulli inequality, so that no very large power is evaluated. -/
theorem gain (t : ℕ) : (2000+t)*2000^t ≤ 2000*2001^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = ((2000+t+1)*2000)*2000^t := by rw [pow_succ]; ring
      _ ≤ ((2000+t)*2001)*2000^t := Nat.mul_le_mul_right _ (by omega)
      _ = ((2000+t)*2000^t)*2001 := by ring
      _ ≤ (2000*2001^t)*2001 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,Nat.mul_assoc]

theorem halving {t m x y : ℕ} (ht : 2000 ≤ t)
    (h : 2001^(t*m)*y ≤ 2000^(t*m)*x) : 2^m*y ≤ x := by
  have step : 2*2000^t ≤ 2001^t := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2000)
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : 2000*2 ≤ 2000+t)).trans (gain t)
  have hm : 2000^(t*m)*2^m ≤ 2001^(t*m) := by
    rw [pow_mul,pow_mul,Nat.mul_comm,← mul_pow]
    exact Nat.pow_le_pow_left step m
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2000^(t*m))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right y hm).trans h

theorem cap_budget (m : ℕ) : cap^(2000*m) ≤ 2^(816000*m) := by
  have h : cap ≤ 2^408 := by
    calc
      _ ≤ 256*(2^2)^200 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 2^8*2^(2*200) := by rw [pow_mul]; rfl
      _ = _ := by rw [← pow_add]
  apply le_trans (Nat.pow_le_pow_left h _)
  rw [← pow_mul,← Nat.mul_assoc]

end Bounds.Sparse
