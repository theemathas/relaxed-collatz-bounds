import Bounds.SignedLift
import Bounds.Congruence

/-! Orbit criterion for 3x+c with fixed signed c prime to six. -/

namespace Bounds.Signed
open RelaxedCollatz

variable {c x y : ℤ}

private theorem changePowers {a b m n : ℕ}
    (h : c ∣ 2^b*y - 3^a*x)
    (ha : 3^m ≡ 3^a [MOD c.natAbs]) (hb : 2^n ≡ 2^b [MOD c.natAbs]) :
    c ∣ 2^n*y - 3^m*x := by
  have ha' : c ∣ (3:ℤ)^m - 3^a := by
    have h' := Int.natAbs_dvd.mp (Nat.modEq_iff_dvd.mp ha.symm)
    push_cast at h'
    exact h'
  have hb' : c ∣ (2:ℤ)^n - 2^b := by
    have h' := Int.natAbs_dvd.mp (Nat.modEq_iff_dvd.mp hb.symm)
    push_cast at h'
    exact h'
  have he : 2^n*y - 3^m*x = 2^b*y - 3^a*x + (2^n-2^b)*y - (3^m-3^a)*x := by ring
  rw [he]
  exact dvd_sub (dvd_add h (dvd_mul_of_dvd_left hb' _)) (dvd_mul_of_dvd_left ha' _)

theorem Orbit.up (hc : c.natAbs.Coprime 6) (h : Orbit c x y) : Orbit c (3*x+c) y := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨P,hp,_,h₃⟩ := commonPeriod hc
  have h' := changePowers h (add_period h₃ a 1) (n:=b) Nat.ModEq.rfl
  rw [mul_one] at h'
  let j := a+P-1
  rw [show a+P = j+1 by unfold j; omega,pow_succ] at h'
  refine ⟨j,b,?_⟩
  rw [mul_add,← mul_assoc,← sub_sub]
  exact dvd_sub h' (dvd_mul_left _ _)

private theorem counts (hc : c.natAbs.Coprime 6) (ho : Orbit c x y)
    {L H : ℚ} (hl : 1 ≤ L) (hh : L < H) :
    ∃ a b : ℕ, 2 ≤ a ∧ 7 ≤ b ∧ c ∣ 2^b*y - 3^a*x ∧
      L < ratio a b ∧ ratio a b < H := by
  obtain ⟨a,b,h⟩ := ho
  obtain ⟨P,hp,h₂,h₃⟩ := commonPeriod hc
  obtain ⟨i,j,ha,hb,hr⟩ := denseClasses a b P hp hl hh
  exact ⟨_,_,ha,hb,changePowers h (add_period h₃ a i) (add_period h₂ b j),hr⟩

private theorem target (hc : c.natAbs.Coprime 6) (ho : Orbit c x y)
    (hy : 0 < y) {l u : ℚ} (h : l < u)
    (h₁ : 200*(y:ℚ) ≤ 200*x+c*l) (h₂ : 200*(y:ℚ) ≤ 200*x+c*u) :
    ∃ a b : ℕ, 2 ≤ a ∧ 7 ≤ b ∧ 133 ≤ scale a b ∧ c ∣ 2^b*y - 3^a*x ∧
      l ≤ normalized c x y a b ∧ normalized c x y a b ≤ u := by
  have hp : 0 < (200:ℚ)*y := by positivity
  have hL := (le_div_iff₀ hp).mpr ((by simpa using h₁) : 1*(200*(y:ℚ)) ≤ 200*x+c*l)
  have hH := (le_div_iff₀ hp).mpr ((by simpa using h₂) : 1*(200*(y:ℚ)) ≤ 200*x+c*u)
  have hr (a b : ℕ) : scale a b = 200 * ratio a b := by unfold scale ratio; ring
  have hn : (c:ℚ) ≠ 0 := by exact_mod_cast nonzero hc
  rcases lt_or_gt_of_ne hn with hm|hm
  · have h' := mul_lt_mul_of_neg_left h hm
    obtain ⟨a,b,ha,hb,he,hs,ht⟩ := counts hc ho hH
      ((div_lt_div_iff_of_pos_right hp).mpr (add_lt_add_right h' (200*x)))
    have H := (div_lt_iff₀ hp).mp hs
    have L := (lt_div_iff₀ hp).mp ht
    refine ⟨a,b,ha,hb,?_,he,(le_div_iff_of_neg hm).mpr ?_,(div_le_iff_of_neg hm).mpr ?_⟩
    all_goals rw [hr]; linarith
  · have h' := mul_lt_mul_of_pos_left h hm
    obtain ⟨a,b,ha,hb,he,hs,ht⟩ := counts hc ho hL
      ((div_lt_div_iff_of_pos_right hp).mpr (add_lt_add_right h' (200*x)))
    have L := (div_lt_iff₀ hp).mp hs
    have H := (lt_div_iff₀ hp).mp ht
    refine ⟨a,b,ha,hb,?_,he,(le_div_iff₀ hm).mpr ?_,(div_le_iff₀ hm).mpr ?_⟩
    all_goals rw [hr]; linarith

private theorem large (hc : c.natAbs.Coprime 6) (hx : 0 < x) (hy : 0 < y)
    (hu : ¬ 3 ∣ y) (ho : Orbit c x y) (h : y+3*(c.natAbs:ℤ) ≤ x) : Path c x y := by
  obtain ⟨X,hX,_,t,hres⟩ := liftBits hc (X:=1) (s:=0) (t:=x-c) (x:=x)
    (by simp) (by decide : 0 ≤ 7)
  obtain ⟨hne,hfacts⟩ := windowFacts X
  obtain ⟨I,hI⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨_,hI',hi⟩ := hfacts I hI
  have hlt : (I.lo:ℚ) < I.hi := by exact_mod_cast hI'
  have hhi : (I.hi:ℚ) ≤ 500 := by exact_mod_cast hi.le
  have low (s : ℚ) (hs : 0 ≤ s) (h' : s ≤ 500) :
      200*(y:ℚ) ≤ 200*x + c*s := by
    have hs₁ : (y:ℚ)+3*(c.natAbs:ℚ) ≤ x := by
      have hq : ((y+3*(c.natAbs:ℤ):ℤ):ℚ) ≤ x := Int.cast_le.mpr h
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using hq
    have hs₂ : -(c.natAbs:ℚ) ≤ c := by
      exact_mod_cast (show -(c.natAbs:ℤ) ≤ c by omega)
    linarith [mul_le_mul_of_nonneg_right hs₂ hs,
      mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℚ) c.natAbs)]
  obtain ⟨a,b,ha,hb,hr,he,hz⟩ := target hc ho hy hlt (low _ (by positivity) (hlt.le.trans hhi))
    (low _ (by positivity) hhi)
  exact criterion hc hx hy hu hX hres ha hb hr he ⟨I,hI,hz⟩

theorem reach_iff (hc : c.natAbs.Coprime 6) (hx : 0 < x) (hx' : 0 < 2*x+c)
    (hy : 0 < y) (hu : ¬3 ∣ y) : Path c x y ↔ Orbit c x y := by
  refine ⟨Path.orbit,fun ho => ?_⟩
  suffices ∀ k : ℕ, y+3*(c.natAbs:ℤ) ≤ x+k → Path c x y from
    this (y+3*c.natAbs).toNat (by omega)
  intro k
  induction k generalizing x with
  | zero =>
    intro h
    exact large hc hx hy hu ho (by omega)
  | succ k ih =>
    intro h
    exact .up hx (ih (x:=3*x+c) (by omega) (by omega) (ho.up hc) (by omega))

end Bounds.Signed
