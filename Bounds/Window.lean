import Bounds.Gap

/-! Sum the interior estimate by telescoping, then apply the result
to intervals measured from a comparison route of ratio at least M/2. -/

namespace Bounds.Offset
open RelaxedCollatz

theorem sum_tail {w : ℕ → ℚ} {s t D : ℕ} {P : ℚ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hD : 0 < D) (hp : 0 ≤ P)
    (hi : ∀ i k, s ≤ i → D ≤ k → i+(k+1) = t → (k+1:ℕ)^2 * w i ≤ P) :
    total w t ≤ total w s + D + P/D := by
  have hs : ∀ k, D ≤ k → ∀ i, s ≤ i → i+k = t →
      total w t ≤ total w i + D + P/D - P/k := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base =>
      intro i _ h
      rw [← h,add_sub_cancel_right]
      exact total_add hw i D
    | succ k hk ih =>
      intro i his hit
      have ht := ih (i+1) (by omega) (by omega)
      rw [total] at ht
      have hb := hi i k his hk hit
      have hk' : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
      push_cast at hb ⊢
      have hstep : w i ≤ P/k - P/(k+1) := by
        field_simp
        linarith [mul_nonneg hk'.le (hw i).1,(hw i).1]
      linarith
  by_cases h : t ≤ s+D
  · have h0 := (total_mono (w:=w) (fun i => (hw i).1) h).trans (total_add hw s D)
    exact h0.trans (le_add_of_nonneg_right (div_nonneg hp (by positivity)))
  · have ht := hs (t-s) (by omega) s le_rfl (by omega)
    exact ht.trans (sub_le_self _ (div_nonneg hp (by positivity)))

def charge (D P : ℕ) (L : ℚ) := 4+(D:ℚ)+8*L*P/D

theorem window_sum {n H q s k t D P : ℕ} {M L : ℚ}
    (hc : Ceiling n H M) (hcost : SquareCost P)
    (hD : 0 < D) (hL : 2 ≤ L)
    (hr : M ≤ ratio q (s+4))
    (lo : (n:ℚ) ≤ ratio q (s+k)*t) (hi : ratio q (s+k)*t ≤ n+5*L*M) :
    total (weight n H M L) (s+k) ≤ total (weight n H M L) s + charge D P L := by
  let w := weight n H M L
  let T := min (s+k) H
  have hT : total w (s+k) = total w T := by
    unfold T
    rcases le_total (s+k) H with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      exact total_flat (fun _ ht => weight_after ht) h
  have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := weight_bounds hc
  have hp : (0:ℚ) ≤ 8*L*P := mul_nonneg (by linarith) (by positivity)
  have hh : ∀ i j, s+4 ≤ i → D ≤ j → i+(j+1) = T → (j+1:ℕ)^2*w i ≤ 8*L*P := by
    intro i j hs _ he
    have ht : ratio q (s+4) ≤ ratio q i := by
      unfold ratio
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
    exact interior hc hcost hL (he.le.trans (min_le_right _ _))
      (he.le.trans (min_le_left _ _)) (hr.trans ht) lo hi
  have ht := sum_tail hw hD hp hh
  have hb := total_add hw s 4
  push_cast at hb
  change total w (s+k) ≤ total w s + _
  rw [hT,charge]
  linarith

theorem global_charge {n H a b x D P : ℕ} {M L : ℚ}
    (hn : 0 < n) (hc : Ceiling n H M) (hcost : SquareCost P)
    (hD : 0 < D) (hL : 30001 ≤ L)
    (p : Runs n a b x) (hb : b ≤ H) (hr : M/2 ≤ ratio a b)
    (hV : V a b x ≤ (n:ℚ)+(4*L+1)*M) :
    Cost.Global x (fun j => total (weight n H M L) (b+j)) (charge D P L) := by
  let w := weight n H M L
  have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := weight_bounds hc
  have hm := hc.pos
  have hp := ratio_pos a b
  have hcap := hc _ _ _ p hb
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold charge
    have h0 : (0:ℚ) ≤ 8*L*P/D := div_nonneg (mul_nonneg (by linarith) (by positivity))
      (by positivity)
    linarith [Nat.cast_nonneg (α:=ℚ) D]
  · exact fun _ _ h => total_mono (w:=w) (fun i => (hw i).1) (Nat.add_le_add_left h b)
  · intro j
    change total w (b+(j+1)) ≤ total w (b+j)+1
    rw [← Nat.add_assoc,total]
    linarith [(hw (b+j)).2]
  · intro q s k t d hd hd' hs he
    change total w (b+(s+k)) ≤ total w (b+s) + charge D P L
    rw [← Nat.add_assoc]
    have h₁ : M ≤ ratio (a+q) (b+s+4) := by
      rw [Nat.add_assoc,ratio_append]
      have h₂ : ratio q (s+4) = 16 * ratio q s := by
        unfold ratio
        rw [pow_add]
        ring
      rw [h₂]
      linarith [mul_le_mul_of_nonneg_left hs hp.le]
    have eq : ratio (a+q) (b+s+k)*t = ratio a b * (x+d) := by
      rw [Nat.add_assoc,ratio_append,he,mul_assoc]
    apply window_sum hc hcost hD (by linarith) h₁
    · rw [eq]
      linarith [ratio_lower p hn,mul_le_mul_of_nonneg_left hd hp.le]
    · rw [eq]
      unfold V at hV
      linarith [mul_le_mul_of_nonneg_right hL hm.le,mul_le_mul_of_nonneg_left hd' hp.le]

end Bounds.Offset
