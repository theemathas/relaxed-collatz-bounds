import RelaxedCollatz.Density

/-! Density of ratios with both exponents in prescribed residue classes.
Proof over the rationals using the upstream unrestricted ratio theorem. -/

namespace Bounds.Signed
open RelaxedCollatz

private theorem powerInterval {H : ℚ} (h : 1 < H) (P : ℕ) :
    ∃ T : ℚ, 1 < T ∧ ∀ r : ℚ, 1 < r → r < T → r^P < H := by
  induction P generalizing H with
  | zero =>
    exact ⟨2,by norm_num,fun r _ _ => by simpa⟩
  | succ P ih =>
    let S := (H+1)/2
    have hs : 1 < S := by unfold S; linarith
    have hp : 0 < S := by linarith
    obtain ⟨T,ht,hh⟩ := ih hs
    refine ⟨min T (H/S),lt_min ht ((lt_div_iff₀ hp).mpr ?_),?_⟩
    · unfold S; linarith
    intro r hr hr'
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr'
    rw [pow_succ,mul_comm]
    exact lt_trans (mul_lt_mul_of_pos_left (hh r hr h₁) (by linarith : 0 < r))
      ((lt_div_iff₀ hp).mp h₂)

private theorem firstCross {L H z r : ℚ} (hr : 0 < r) (h₀ : r ≤ L) (hz : 1 < z)
    (hstep : L*z < H) : ∃ n : ℕ, L < r*z^n ∧ r*z^n < H := by
  have h : ∃ i : ℕ, L < r*z^i := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L/r) hz
    exact ⟨k,by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hk⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  have hpos : 0 < Nat.find h := by
    have h' := Nat.find_spec h
    by_contra! he
    rw [show Nat.find h = 0 by omega,pow_zero,mul_one] at h'
    exact h'.not_ge h₀
  have prev := not_lt.mp (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega))
  have hh := mul_le_mul_of_nonneg_right prev (by linarith : 0 ≤ z)
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hpos] at hh
  exact hh.trans_lt hstep

theorem denseClasses (a₀ b₀ P : ℕ) (hp : 0 < P) {L H : ℚ} (hl : 1 ≤ L) (hh : L < H) :
    ∃ i j : ℕ, 2 ≤ a₀ + P*i ∧ 7 ≤ b₀ + P*j ∧
      L < ratio (a₀ + P*i) (b₀ + P*j) ∧ ratio (a₀ + P*i) (b₀ + P*j) < H := by
  have hL : 0 < L := by linarith
  obtain ⟨T,hT,hpT⟩ := powerInterval ((one_lt_div hL).mpr hh) P
  obtain ⟨u,v,_,hu,hv⟩ := dense_ratio le_rfl hT
  let z := ratio u v ^ P
  have hz : 1 < z := one_lt_pow₀ hu (by omega)
  have hstep : L*z < H := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp (hpT _ hu hv)
  let b := b₀ + P*7
  let a := a₀ + P*(b+2)
  have hb : 7 ≤ b := by unfold b; omega
  have ha : b+2 ≤ a := Nat.le_add_left _ _ |>.trans' (Nat.le_mul_of_pos_left _ hp)
  let r := ratio a b
  have hr : 0 < r := ratio_pos _ _
  have h₀ : r ≤ L := by
    apply le_trans _ hl
    rw [show r = 2^b / (3:ℚ)^a by rfl,div_le_one (by positivity)]
    exact (pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) (by norm_num : (2:ℚ) ≤ 3) b).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨n,hn⟩ := firstCross hr h₀ hz hstep
  refine ⟨b+2+u*n,7+v*n,?_⟩
  rw [show a₀ + P*(b+2+u*n) = a+u*(P*n) by unfold a; ring,
    show b₀+P*(7+v*n) = b+v*(P*n) by unfold b; ring,ratio_iter,pow_mul]
  exact ⟨by omega,by omega,hn⟩

private theorem periodAux {m u i j : ℕ} (hc : m.Coprime u) (hij : i < j)
    (he : u^i ≡ u^j [MOD m]) : ∃ p : ℕ, 0 < p ∧ u^p ≡ 1 [MOD m] := by
  refine ⟨j-i,by omega,?_⟩
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_right i)
  rw [← pow_add,Nat.add_sub_of_le hij.le,mul_one]
  exact he.symm

theorem period {m u : ℕ} (hm : 0 < m) (hc : m.Coprime u) :
    ∃ p : ℕ, 0 < p ∧ u^p ≡ 1 [MOD m] := by
  let f : Fin (m+1) → Fin m := fun i => ⟨u^i.val%m,Nat.mod_lt _ hm⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have he' : u^i.val ≡ u^j.val [MOD m] := congrArg Fin.val he
  rcases lt_or_gt_of_ne hne with h|h
  · exact periodAux hc h he'
  · exact periodAux hc h he'.symm

theorem add_period {m u p : ℕ} (h : u^p ≡ 1 [MOD m]) (a i : ℕ) :
    u^(a+p*i) ≡ u^a [MOD m] := by
  rw [pow_add,pow_mul]
  simpa using (h.pow i).mul_left (u^a)

theorem commonPeriod {c : ℤ} (hc : c.natAbs.Coprime 6) :
    ∃ P : ℕ, 0 < P ∧ 2^P ≡ 1 [MOD c.natAbs] ∧ 3^P ≡ 1 [MOD c.natAbs] := by
  have hm : 0 < c.natAbs := by
    by_contra! h
    rw [show c.natAbs = 0 by omega] at hc
    exact (by decide : ¬Nat.Coprime 0 6) hc
  obtain ⟨p,hp,h₂⟩ := period hm (hc.of_dvd_right (by decide : 2 ∣ 6))
  obtain ⟨q,hq,h₃⟩ := period hm (hc.of_dvd_right (by decide : 3 ∣ 6))
  refine ⟨p*q,by positivity,?_,?_⟩
  · rw [pow_mul]
    simpa using h₂.pow q
  · rw [Nat.mul_comm,pow_mul]
    simpa using h₃.pow p

end Bounds.Signed
