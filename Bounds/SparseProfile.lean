import Bounds.SparseIterate

/-!
Uniform dependence on m in the sparse affine expansion theorem. One
linear budget R controls all operations and exponents after multiplication
by L+1. The coefficients and term ratios are bounded by 2^R.
-/

namespace Bounds.Sparse
open RelaxedCollatz

def Profile (m J R : ℕ) : Prop :=
  ∀ L x : ℕ, 0 < x → Nat.log 2 x ≤ L →
    Within x 1 (R*(L+1)) ∨
    ∃ y a b, Runs x a b y ∧ 2^m*y ≤ x ∧ a ≤ b ∧ a+b ≤ R*(L+1) ∧
      1 ≤ ratio a b ∧ ratio a b ≤ ((2^R:ℕ):ℚ) ∧
      Expansion J (2^R) (R*(L+1)) (ratio a b*y-x)

def Profiles : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, ∃ J : ℕ, 0 < J ∧ J ≤ c*(m+1) ∧ Profile m J (c*(m+1))

theorem profile (step : ∀ x : ℕ, 50000 ≤ x →
    Drop x (11000000000 * Nat.log 2 x) 51000000)
    {M : ℕ} (small : ∀ x : ℕ, 0 < x → x ≤ 50000 → Within x 1 M)
    {m J R : ℕ} (hJ : (2000*m)*51000000 ≤ J)
    (hR : 22000000000000*m+M ≤ R) : Profile m J R := by
  intro L x hx hl
  have hn : (2000*m)*(11000000000*L)+M ≤ R*(L+1) := by
    have h := Nat.mul_le_mul_right L (show 22000000000000*m ≤ R by omega)
    rw [show (2000*m)*(11000000000*L) = (22000000000000*m)*L by ring,Nat.mul_succ]
    exact Nat.add_le_add h (by omega)
  rcases iterate_drops step small (2000*m) L x hx hl with p | ⟨a,b,y,p,cost,hy,lo,up,e⟩
  · exact .inl (p.weaken hn)
  have hk : cap^(2000*m) ≤ 2^R :=
    (cap_budget m).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have budget : (2000*m)*(11000000000*L) ≤ R*(L+1) := (Nat.le_add_right _ _).trans hn
  exact .inr ⟨y,a,b,p,halving le_rfl hy,ratio_counts lo,cost.trans budget,lo,
    up.trans (by exact_mod_cast hk),
    (e.mono hk budget).weaken (by positivity) hJ le_rfl⟩

theorem profiles_of_rules (localRule : LocalRule) (loopRule : LoopRule) (choices : ChoiceRule) :
    Profiles := by
  obtain ⟨M,small⟩ := small_bound 50000
  let c := 22000000000000+M
  refine ⟨c,by omega,?_⟩
  intro m
  have hc : 22000000000000*m+M+1 ≤ c*(m+1) := by
    unfold c
    rw [Nat.mul_succ,Nat.add_mul]
    omega
  refine ⟨(2000*m)*51000000+1,by omega,by omega,?_⟩
  exact profile (descent localRule loopRule choices) small (by omega) (by omega)

theorem Profile.blockAt {m J R : ℕ} (p : Profile m J R) : BlockAt m J (2^R) := by
  intro L x hx hl
  have h : R*(L+1) ≤ 2^R*(L+1) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  rcases p L x hx hl with r | ⟨y,a,b,path,hy,hc,cost,_,_,e⟩
  · exact .inl (r.weaken h)
  · exact .inr ⟨y,a,b,path,hy,hc,cost.trans h,e.sparseEq (by positivity) h⟩

theorem Profiles.linear (p : Profiles) : LinearBlocks := by
  obtain ⟨c,_,p⟩ := p
  refine ⟨c,?_⟩
  intro m
  obtain ⟨J,_,hj,h⟩ := p m
  exact ⟨J,2^(c*(m+1)),hj,by positivity,h.blockAt⟩

end Bounds.Sparse
