import Bounds.LadderTaoEstimate

/-! Fourier translation with e extra trits. The prefix length and
energy budget use the larger modulus 3^(e+R), while the number of
occupied bit positions is R. -/

noncomputable section
namespace Bounds.Tao.Extra
open Finset
open scoped Classical

def Raw (A B : ℕ) (C : ℝ) : Prop :=
  ∀ (r e h b : ℕ) (k : ℤ), B*e ≤ r → ¬(3:ℤ)^(h+1) ∣ k →
    (r+1:ℝ)^A * ‖∑ w ∈ words b (r+h), χ (e+(r+h)) (k*value w)‖ ≤ C*2^b

variable {A B R e j s l r P : ℕ} {C : ℝ} {f : ℤ → ℂ} {δ : ℤ}

private theorem suffix (h : Raw A B C) (hc : 0 ≤ C)
    (hR : R=j+r) (hd : 1 ≤ e) (hb : 40*(B+1)*e ≤ R) (hj : 8*j < 7*(e+R))
    (hδ : 3^R ∣ δ) (b k : ℕ) :
    ‖(χ (e+R) (k*δ)-1) * ∑ y ∈ words b r, χ (e+R) (k*(3^j*value y))‖ ≤
      2*C*2^b / (((↑(e+R:ℕ)):ℝ)/40)^A := by
  rw [mul_assoc,Nat.succ_mul B e] at hb
  have hpos : 0 < ((↑(e+R:ℕ)):ℝ)/40 := by positivity
  by_cases hk : (3:ℤ)^e ∣ k
  · have h₁ : (3:ℤ)^(e+R) ∣ k*δ := by rw [pow_add]; exact mul_dvd_mul hk hδ
    rw [χ_iff.mpr h₁,sub_self,zero_mul,norm_zero]
    positivity
  have hh : ‖χ (e+R) (k*δ)-1‖ ≤ 2 := (norm_sub_le ..).trans (by simp;norm_num)
  let m := r-(e-1)
  have he : m+(e-1) = r := by unfold m; omega
  have hp : B*e ≤ m := by unfold m; omega
  have hi := h m e (e-1) b k hp (by rwa [Nat.sub_add_cancel hd])
  rw [he] at hi
  have ht : ((↑(e+R:ℕ)):ℝ)/40 ≤ m+1 := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show e+R ≤ (m+1)*40 by omega)
  rw [norm_mul,le_div_iff₀ (by positivity)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    (pow_le_pow_left₀ hpos.le ht _) (by positivity) (by positivity)).trans
  rw [show e+R = j+(e+r) by omega]
  simp_rw [mul_left_comm (k:ℤ) ((3:ℤ)^j),χ_drop]
  linarith only [hi]

private theorem cut_le (h : Raw A B C) (hc : 0 ≤ C)
    (hr : R=j+r) (hd : 1 ≤ e) (hb : 40*(B+1)*e ≤ R)
    (hj : 8*j < 7*(e+R)) (hs : (3:ℕ)^(e+R) ≤ 2^l)
    (hp : Periodic (e+R) f) (hf : ∀ x, ‖f x‖ ≤ 1) (hδ : 3^R ∣ δ) (s P : ℕ) :
    ‖∑ v ∈ cut l j P, row f δ r s j v‖ ≤
      (2:ℝ)^(s+l)*(2*C*(P+1)/(((↑(e+R:ℕ)):ℝ)/40)^A) := by
  have he := osc hp hf (prefix_energy s l j P hs)
    (suffix h hc hr hd hb hj hδ s) (by positivity) (by positivity)
  unfold row test
  push_cast
  unfold carrier at he
  apply he.trans
  rw [pow_add]
  push_cast
  exact le_of_eq (by ring)

private theorem slice_le (h : Raw A B C) (hc : 0 ≤ C)
    (hr : R=j+r) (hd : 1 ≤ e) (hd' : 40*(B+1)*e ≤ R)
    (hp : Periodic (e+R) f) (hf : ∀ x, ‖f x‖ ≤ 1) (hδ : 3^R ∣ δ)
    (s : ℕ) (hP : 0 < P) :
    ‖∑ v ∈ (range (layers (e+R))).powersetCard j, row f δ r s j v‖ ≤
      (2:ℝ)^(s+layers (e+R))*noise A (e+R) P C := by
  have h₁ : 0 ≤ 2*C*(P+1)/(((↑(e+R:ℕ)):ℝ)/40)^A := by positivity
  have h₂ : 0 ≤ 2*(layers (e+R):ℝ)/P := by positivity
  have h₃ : 0 ≤ 4*q₀^(e+R) := by have := q₀_pos; positivity
  rcases le_or_gt (7*(e+R)) (8*j) with hj|hj
  · apply (triv_sum _ (fun v _ => row_le hf δ r s j v)).trans
    apply le_trans (mul_le_mul_of_nonneg_right (leading le_rfl hj) (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (show 4*q₀^(e+R) ≤ noise A (e+R) P C by unfold noise; linarith only [h₁,h₂])
      (by positivity))
    rw [pow_add]
    exact le_of_eq (by ring)
  have hd₁ := cut_le h hc hr hd hd' hj (layers_lower (e+R)) hp hf hδ s P
  have hd₂ : ‖∑ v ∈ discarded (layers (e+R)) j P, row f δ r s j v‖ ≤
      2^(s+layers (e+R))*(2*(layers (e+R):ℝ)/P) := by
    apply (triv_sum _ (fun v _ => row_le hf δ r s j v)).trans
    apply le_trans (mul_le_mul_of_nonneg_right
      (discarded_card (layers (e+R)) j hP) (by positivity))
    rw [pow_add]
    exact le_of_eq (by ring)
  have he := sum_filter_add_sum_filter_not ((range (layers (e+R))).powersetCard j)
    (fun v => value v ≤ 2^(layers (e+R))*P) (row f δ r s j)
  simp only [not_le] at he
  rw [←he]
  apply (norm_add_le ..).trans
  apply le_trans (add_le_add hd₁ hd₂)
  unfold noise
  linarith only [mul_nonneg (show 0 ≤ (2:ℝ)^(s+layers (e+R)) by positivity) h₃]

theorem sliced_test (h : Raw A B C) (hc : 0 ≤ C) (hd : 1 ≤ e) (hd' : 40*(B+1)*e ≤ R)
    (hp : Periodic (e+R) f) (hf : ∀ x, ‖f x‖ ≤ 1) (hδ : 3^R ∣ δ)
    (b : ℕ) (hP : 0 < P) :
    ‖∑ w ∈ words b R, test f δ (value w)‖ ≤ ((↑(e+R:ℕ))+1:ℝ)*(2^b*noise A (e+R) P C) := by
  have nn := noise_nonneg A (e+R) P hc
  rw [mul_assoc,Nat.succ_mul B e] at hd'
  have ht : 40*(B+1)*e ≤ R := by rwa [mul_assoc,Nat.succ_mul B e]
  rcases le_or_gt b (layers (e+R)) with hb|hb
  · apply (triv_sum _ (fun w _ => test_le hf _ _)).trans
    have h₁ : ((words b R).card:ℝ) ≤ 2*q₀^(e+R)*2^b :=
      (Nat.cast_le.mpr (card_le_card (words_subset b R))).trans (leading hb (by omega))
    have h₂ : 4*q₀^(e+R) ≤ noise A (e+R) P C := by
      unfold noise
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2:ℝ)^b),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (e+R)) (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^b) nn)]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hb.le
  rw [sum_split (test f δ) (by omega : 0<s)]
  apply (triv_sum _ (a:=(2:ℝ)^(s+layers (e+R))*noise A (e+R) P C)
    (fun j hj => slice_le h hc (by have := mem_range.mp hj;omega : R=j+(R-j)) hd ht
      hp hf hδ s hP)).trans
  rw [card_range]
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) e])
    (mul_nonneg (by positivity) nn)


theorem translate (h : Raw (2*A+3) B C) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (b e r : ℕ), 1 ≤ e → 40*(B+1)*e ≤ r →
      ∀ f : ℤ → ℂ, Periodic (e+r) f → (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℤ, 3^r ∣ δ →
          ‖∑ w ∈ words b r, test f δ (value w)‖ ≤ D/r^A * (2:ℝ)^b := by
  obtain ⟨D,hD,h₀⟩ := noise_bound A hC
  refine ⟨D,hD,?_⟩
  intro b e r he hr f hp hf δ hδ
  have h' : 1 ≤ e+r := by omega
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hr)
  apply (sliced_test h hC.le he hr hp hf hδ b
    (by positivity : 0 < (e+r)^(A+2))).trans
  rw [mul_left_comm,mul_comm (D/_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (h₀ _ h').trans
  exact div_le_div_of_nonneg_left hD.le (by positivity)
    (pow_le_pow_left₀ hr'.le (Nat.cast_le.mpr (by omega)) _)

end Bounds.Tao.Extra
