import Bounds.SparseReverseIterate

/-!
Quantitative reverse blocks. They start at a unit x between 2^(-R)y
and 2^(-m)y, and end at the prescribed unit y. The cost and every
term exponent sum are bounded by R*(L+1), where R is linear in m.
-/

namespace Bounds.Sparse.Reverse
open RelaxedCollatz

def Profile (m J R : ℕ) : Prop :=
  ∀ L y : ℕ, y%3 ≠ 0 → Nat.log 2 y ≤ L →
    Within 1 y (R*(L+1)) ∨
    ∃ x a b, x%3 ≠ 0 ∧ Runs x a b y ∧ 2^m*x ≤ y ∧ y ≤ 2^R*x ∧
      a ≤ b+R ∧ a+b ≤ R*(L+1) ∧
      Expansion J (2^R) (R*(L+1)) (ratio a b*y-x)

def Profiles : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, ∃ J : ℕ, 0 < J ∧ J ≤ c*(m+1) ∧ Profile m J (c*(m+1))

theorem counts {a b R : ℕ} (h : 1 ≤ ((2^R:ℕ):ℚ)*ratio a b) : a ≤ b+R := by
  rw [ratio,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,Nat.cast_pow,
    Nat.cast_ofNat,← pow_add,Nat.add_comm R] at h
  have h' : 3^a ≤ 2^(b+R) := by exact_mod_cast h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤3) a).trans h')

theorem profile {K M : ℕ} (step : ∀ y : ℕ, Inverse.limit ≤ y →
    y%3 ≠ 0 → Drop y (K * Nat.log 2 y) 140000)
    (small : ∀ y : ℕ, y%3 ≠ 0 → y ≤ Inverse.limit → Within 1 y M)
    {m J R : ℕ} (hJ : (2000*m)*140000 ≤ J)
    (hs : 1632000*m ≤ R) (hR : (2000*m)*K + M ≤ R) : Profile m J R := by
  intro L y hy hl
  have hn : (2000*m)*(K*L)+M ≤ R*(L+1) := by
    rw [← Nat.mul_assoc,Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  rcases iterate_drops step small (2000*m) L y hy hl with p | ⟨a,b,x,hx,p,cost,hg,he,lo,_,e⟩
  · exact .inl (p.weaken hn)
  have hk : size^(2000*m) ≤ 2^R :=
    (size_budget m).trans (Nat.pow_le_pow_right (by decide) hs)
  have budget : (2000*m)*(K*L) ≤ R*(L+1) := (Nat.le_add_right _ _).trans hn
  exact .inr ⟨x,a,b,hx,p,halving le_rfl hg,he.trans (Nat.mul_le_mul_right x hk),
    counts (lo.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (ratio_pos a b).le)),
    cost.trans budget,(e.mono hk budget).weaken (by positivity) hJ le_rfl⟩

theorem log_control {x y R : ℕ} (hy : 0 < y) (h : y ≤ 2^R*x) :
    Nat.log 2 y ≤ R + Nat.log 2 x := by
  have hu := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1<2) x)
    (by positivity : 0 < 2^R)
  rw [← pow_add,Nat.add_succ] at hu
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hy.ne' (h.trans_lt hu))

/-- Even measured in terms of the smaller endpoint, the expansion
meets the forward interface with K at most 2^(2R). -/
theorem sparseEq {J R x y a b : ℕ} (hy : 0 < y)
    (h : y ≤ 2^R*x)
    (p : Expansion J (2^R) (R*(Nat.log 2 y+1)) (ratio a b*y-x)) :
    SparseEq J (2^(2*R)) (Nat.log 2 x) x y a b := by
  apply (p.mono (Nat.pow_le_pow_right (by decide : 0<2) (by omega : R ≤ 2*R))
    le_rfl).sparseEq (by positivity)
  have hlo := log_control hy h
  have hp : R*(R+1) ≤ 2^(2*R) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self
  apply le_trans _ (Nat.mul_le_mul_right (Nat.log 2 x+1) hp)
  rw [Nat.mul_assoc,Nat.mul_succ (R+1)]
  exact Nat.mul_le_mul_left R (by rw [Nat.succ_mul]; omega)

end Bounds.Sparse.Reverse

namespace Bounds

theorem reverseProfiles : Sparse.Reverse.Profiles := by
  obtain ⟨K,step⟩ := Sparse.Reverse.descent
  obtain ⟨M,small⟩ := Inverse.small_bound Inverse.limit
  let c := 2000000000 + 2000*K + M
  refine ⟨c,by omega,?_⟩
  intro m
  have hc : 2000000000*m + (2000*m)*K + M + 1 ≤ c*(m+1) := by
    unfold c
    rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul,show (2000*m)*K = 2000*K*m by ring]
    omega
  refine ⟨(2000*m)*140000+1,by omega,by omega,?_⟩
  exact Sparse.Reverse.profile step small (by omega) (by omega) (by omega)

end Bounds
