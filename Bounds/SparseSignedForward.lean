import Bounds.SparseSignedPrecision
import Bounds.SparseVerified

/-!
An ordinary surrogate X for a signed source x may be arbitrarily large.
The cost bound here depends only on x. In a ready state the exact power
of two dividing Y+1 is controlled by the precision of x−cX and the
current number of up steps.
-/

namespace Bounds.Signed.Forward
open RelaxedCollatz

variable {c : ℤ} {x X T : ℕ}

theorem loop (h : Lift 2 c x X T) (hx : 0 < x) (hc : 10*c.natAbs ≤ x)
    {a b y n : ℕ} {d : ℚ} (hy : 0 < y) (hn : a+b ≤ n)
    (hd : 1 ≤ d) (hd' : d ≤ 5/2) (he : (X:ℚ)+d = ratio a b*(y+1))
    (ht : 2*n+Nat.log 2 x+2 ≤ T) :
    ∃ i j z, Runs y i j z ∧ i+j ≤ 4*n+2*Nat.log 2 x+5 ∧
      52/1000 ≤ ratio i j ∧ (y:ℚ)+1 = ratio i j*(z+1/2) := by
  obtain ⟨hs,hl⟩ := Bool.and_eq_true_iff.mp loops_verified
  obtain ⟨k,t,ht',ho⟩ := split_two (y+1) (by omega)
  have eq : ((3^a:ℕ):ℚ)*(X+d) = ((2:ℕ):ℚ)^k*((2^b*t:ℕ):ℚ) := by
    have h' : (y:ℚ)+1 = 2^k*t := by exact_mod_cast ht'
    rw [he,h']
    unfold ratio
    push_cast
    field_simp
  have hun : 3^a ≤ 2^(2*n) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<3) (by omega : a ≤ n)).trans
      (Nat.pow_le_pow_left (by decide) n)
  have hb := h.valuation (by decide) hx hc (by positivity) hun
    (abs_le.mpr ⟨by linarith,by linarith⟩) eq ht
  have h : Loop y k t := by
    rcases lt_or_ge k 16 with hk|hk
    · exact smallLoops_sound hs ht' hk
    · exact largeLoops_sound hl hy ht' hk
  obtain ⟨a,z,p,ha,hr,hz⟩ := h
  have he : z%2 = 0 := by
    have hh : (3^a*t)%2 = 1 := by rw [Nat.mul_mod,three_pow_odd,ho]
    omega
  have hd := Runs.down (Runs.nil (z/2))
  rw [show 2*(z/2) = z by omega] at hd
  refine ⟨a,k+1,z/2,p.append hd,by omega,?_,?_⟩
  · have hs : ratio a (k+1) = 2 * ratio a k := by
      unfold ratio
      rw [pow_succ']
      ring
    linarith
  · have ht' : (y:ℚ)+1 = 2^k*t := by exact_mod_cast ht'
    have hz' : (2:ℚ)*(z/2:ℕ)+1 = 3^a*t := by
      exact_mod_cast (show 2*(z/2)+1 = 3^a*t by omega)
    rw [ht',ratio,pow_succ]
    field_simp
    linear_combination -hz'

open Bounds.Sparse (cap Expansion cap_ge_q offset_nonneg half_term)

theorem pass (lift : Lift 2 c x X T) (hx : 0 < x) (hc : 10*c.natAbs ≤ x)
    {n s : ℕ} (hX : 50000 ≤ X) (hX4 : X%4 = 3)
    {d : ℚ} (hd : 1 ≤ d) (hd' : d ≤ 5/2) (ready : Ready X n d)
    (exp : Expansion s cap n d) (ht : 2*n+Nat.log 2 x+2 ≤ T) :
    ∃ d' : ℚ, d+1/256 ≤ d' ∧
      Sparse.Outcome X (5*n + 2*Nat.log 2 x + 26001000) (s+130003) d' := by
  obtain ⟨a,b,y,p,h,ha,hr,he⟩ := ready
  have hy := Within.pos (n:=n) (x:=X) (y:=y) ⟨a,b,p,h⟩ (by omega)
  obtain ⟨i,j,z,q,hq,hs,hs'⟩ := loop lift hx hc hy h hd hd' he ht
  have hpos := ratio_pos a b
  have low : 1/128 ≤ ratio (a+i) (b+j) := by
    rw [ratio_append]
    linarith [mul_le_mul_of_nonneg_left hs hpos.le]
  have eq : (X:ℚ)+d = ratio (a+i) (b+j) * (z+1/2) := by
    rw [he,hs',ratio_append,mul_assoc]
  have high : ratio (a+i) (b+j) ≤ 5 := by
    linarith [offset_nonneg (p.append q) (by omega)]
  have more : Expansion (s+1) cap (n+i+j) (ratio (a+i) (b+j)*z-X) := by
    rw [show ratio (a+i) (b+j)*z-X = d + -(ratio (a+i) (b+j)/2) by linarith]
    exact (exp.mono le_rfl (by omega)).add
      ((half_term (by omega) low high).mono le_rfl (by omega))
  obtain ⟨d',hi,out⟩ := Sparse.stage localRule choiceRule hX hX4 hd hd'
    130000 (p.append q) (by omega) (by omega) low (by linarith [cap_ge_q])
    (by norm_num; linarith) (by linarith) (by linarith) more
  exact ⟨d',hi,out.weaken (by omega) (by omega)⟩

theorem iterate (fuel : ℕ) :
    ∃ K : ℕ, ∀ {c : ℤ} {x X T n s : ℕ} {d : ℚ}, Lift 2 c x X T → 0 < x →
      10*c.natAbs ≤ x → 50000 ≤ X → X%4 = 3 → 1 ≤ d →
      5/2 < d + fuel/256 → Sparse.Outcome X n s d → K*(n+Nat.log 2 x+1) ≤ T →
      Sparse.Drop X (K*(n+Nat.log 2 x+1)) (s+fuel*130003) := by
  induction fuel with
  | zero =>
    refine ⟨1,?_⟩
    intro c x X T n s d _ _ _ _ _ _ hf out _
    simp only [Nat.cast_zero,zero_div,add_zero] at hf
    exact (out.resolve_right (fun h => hf.not_ge h.1)).weaken (by omega) (by omega)
  | succ fuel ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨30000000+K*30000000,?_⟩
    intro c x X T n s d lift hx hc hX hX4 hd hf out ht
    rw [Nat.add_mul,Nat.mul_assoc K] at ht ⊢
    rcases out with out | ⟨hd',ready,exp⟩
    · exact out.weaken (by omega) (by omega)
    obtain ⟨d',hi,out'⟩ := pass lift hx hc hX hX4 hd hd' ready exp (by omega)
    push_cast at hf
    have hb : K*(5*n+2*Nat.log 2 x+26001000+Nat.log 2 x+1) ≤
        K*(30000000*(n+Nat.log 2 x+1)) := Nat.mul_le_mul_left K (by omega)
    have h' := hK lift hx hc hX hX4 (by linarith) (by linarith) out' (by omega)
    exact h'.weaken (by omega) (by omega)

theorem descent :
    ∃ K : ℕ, 0 < K ∧ ∀ {c : ℤ} {x X T : ℕ}, Lift 2 c x X T → 0 < x →
      10*c.natAbs ≤ x → 50000 ≤ X → K*(Nat.log 2 x+1) ≤ T →
      Sparse.Drop X (K*(Nat.log 2 x+1)) 51000000 := by
  obtain ⟨K,hK⟩ := iterate 385
  refine ⟨300+K*301,by omega,?_⟩
  intro c x X T lift hx hc hX ht
  rw [Nat.add_mul,Nat.mul_assoc K] at ht ⊢
  by_cases h : X%4 = 3
  · rcases localRule X with p | ⟨j,k,d,shadow,ready⟩
    · exact (Sparse.start_short hX p).weaken (by omega) (by decide)
    have exp := Sparse.shadow_term (a:=0) (b:=0) shadow
      (by rw [Sparse.ratio_zero]; norm_num) (by rw [Sparse.ratio_zero]; norm_num)
    rw [Sparse.ratio_zero,one_mul] at exp
    obtain ⟨_,hd,hd',_⟩ := shadow
    have hb := Nat.mul_le_mul_left K (by omega :
      300+Nat.log 2 x+1 ≤ 301*(Nat.log 2 x+1))
    have result := hK (n:=300) (s:=1) lift hx hc hX h hd
      (by norm_num; linarith) (.inr ⟨hd',ready hX,exp.mono le_rfl (by decide)⟩) (by omega)
    exact result.weaken (by omega) (by decide)
  · exact (Sparse.start_short hX (Sparse.easy h)).weaken (by omega) (by decide)

end Bounds.Signed.Forward
