import Bounds.BasinAveragedCut

/-!
# Contracting constants for the two-pass comparison

First freeze a short cut fraction. Choose C in terms of its
comparison cost. Then pick a shorter cut fraction depending on C.
Only after both costs are fixed do we choose the margin ε and
the block count L.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter
open scoped Classical

structure Scheme (C ε : ℝ) (L : ℕ) : Prop where
  c : 1 ≤ C
  e : 0 < ε
  small : ε ≤ 1/4
  size : 2 ≤ L
  charge : C ≤ ε*L
  mart : 500*C^2 ≤ ε^2*L
  major : ∃ (H : ℝ) (M : ℕ), 1 ≤ H ∧ H ≤ C/10 ∧ M ≤ ε*L ∧
    (40001+5*H)*ε ≤ 1/10 ∧ Cuts 100000 H M
  minor : ∃ (Q M : ℕ) (H : ℝ), 1 ≤ Q ∧ 100000*(C+1) ≤ Q ∧ 1 ≤ H ∧ M ≤ ε*L ∧
    (40001+5*H)*ε ≤ 1/10 ∧ Cuts Q H M

theorem choose_scheme (h : Averaged) : ∃ C ε : ℝ, ∃ L : ℕ, Scheme C ε L := by
  obtain ⟨A,ha,hA⟩ := h 100000 (by decide)
  obtain ⟨m,hm⟩ := eventually_atTop.mp hA
  let C := 10*A
  have hc : 1 ≤ C := by unfold C;linarith only [ha]
  obtain ⟨Q,hQ⟩ := exists_nat_gt (100000*(C+1))
  have hq : 1 ≤ Q := by exact_mod_cast (by linarith only [hQ,hc] : (1:ℝ)≤Q)
  obtain ⟨B,hb,hB⟩ := h Q hq
  obtain ⟨n,hn⟩ := eventually_atTop.mp hB
  let t := 10*(40001+5*A+5*B)
  have ht : 4 ≤ t := by unfold t;linarith only [ha,hb]
  have ht' : 0 < t := by linarith
  let ε := 1/t
  have he : 0<ε := by unfold ε; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt
    (2 + C/ε + (500*C^2)/ε^2 + m/ε + n/ε)
  have hC := zero_lt_one.trans_le hc
  have h₀ := show 0 ≤ C/ε by positivity
  have h₁ := show 0 ≤ (500*C^2)/ε^2 by positivity
  have h₂ := show (0:ℝ) ≤ m/ε by positivity
  have h₃ := show (0:ℝ) ≤ n/ε by positivity
  refine ⟨C, ε, L, hc, he, ?_,?_,?_,?_,⟨A,m,ha,by unfold C; linarith,?_,?_,hm⟩,
    ⟨Q,n,B,hq,hQ.le,hb,?_,?_,hn⟩⟩
  · exact one_div_le_one_div_of_le (by norm_num) ht
  · exact_mod_cast (by linarith only [hL,h₀,h₁,h₂,h₃] : (2:ℝ)≤L)
  · rw [mul_comm,←div_le_iff₀ he]
    linarith only [hL,h₁,h₂,h₃]
  · rw [mul_comm _ (L:ℝ),←div_le_iff₀ (by positivity)]
    linarith only [hL,h₀,h₂,h₃]
  · rw [mul_comm,←div_le_iff₀ he]
    linarith only [hL,h₀,h₁,h₃]
  · unfold ε
    rw [←mul_div_assoc,div_le_div_iff₀ ht' (by norm_num)]
    unfold t
    linarith only [hb]
  · rw [mul_comm,←div_le_iff₀ he]
    linarith only [hL,h₀,h₁,h₂]
  · unfold ε
    rw [←mul_div_assoc,div_le_div_iff₀ ht' (by norm_num)]
    unfold t
    linarith only [ha]

variable {C E ε u H : ℝ} {L N m M i d : ℕ}

private theorem absorbed (hE : E = ε*(u*N)) (h₁ : 1 ≤ E)
    (hb : (40001+5*H)*ε ≤ 1/10) (hu : 0 ≤ u) :
    (40000+5*H)*E + 1 ≤ (u*N)/10 := by
  have ht := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ u*N by positivity)
  rw [mul_assoc (40001+5*H),←hE] at ht
  linarith only [ht,h₁]

theorem Scheme.drift (p : Scheme C ε L) (b : Band C N u E)
    (hE : E = ε*(u*N)) (h₁ : 1 ≤ E) (hl : ε*L ≤ E) (he : E ≤ (u*N)/4)
    (hm : m ≤ N) (hd : d < 2^i) :
    -(C*(u*N-E)) ≤ avg m (inc i m d) := by
  obtain ⟨H,M,hH,hc,hM,hb,h⟩ := p.major
  have hu := b.slope
  have hC := p.c
  have h₀ : u*N ≤ C*(u*N) := le_mul_of_one_le_left (by positivity) hC
  have h₂ := mul_le_mul_of_nonneg_left he (zero_le_one.trans hC)
  rcases le_or_gt M m with h'|h'
  · have hr : 10000*(C+1) ≤ C/5*(100000:ℕ) := by
      push_cast
      linarith only [hC]
    have h'₁ := b.cut hC hm hd (by decide) h h' (by have := zero_lt_one.trans_le hC; positivity) hr
    have h'₂ : u*m-gap m ≤ u*N := (sub_le_self _ (gap_nn m)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hu)
    have h'₃ := mul_le_mul_of_nonneg_left h'₂ (zero_le_one.trans hH)
    have h'₄ := mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ u*N by positivity)
    linarith only [h'₁,h'₃,h'₄,absorbed hE h₁ hb hu,gap_nn m,h₂,h₀,h₁,he]
  have h₃ : (m:ℝ) ≤ E := (Nat.cast_le.mpr h'.le).trans (hM.trans hl)
  rw [←avg_const m (-(C*(u*N-E)))]
  apply avg_mono
  intro x
  linarith only [(abs_le.mp (inc_abs i m d x)).1,h₀,h₂,h₃,h₁,he]

theorem Scheme.bias (p : Scheme C ε L) (b : Band C N u E)
    (hE : E = ε*(u*N)) (h₁ : 1 ≤ E) (hl : ε*L ≤ E) (he : E ≤ (u*N)/4)
    (hm : m ≤ N) : gap m ≤ u*N-E := by
  obtain ⟨Q,M,H,hQ,hq,hH,hM,hb,h⟩ := p.minor
  have hu := b.slope
  have hC := p.c
  by_cases h' : (m:ℝ) ≤ E
  · linarith only [gap_le m,h',he,h₁]
  have h₀ := lt_of_not_ge h'
  have hm' : M ≤ m := Nat.cast_le.mp ((hM.trans hl).trans h₀.le)
  have hm₀ : 0 < m := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have hr : 10000*(C+1) ≤ (1/10:ℝ)*Q := by linarith only [hq]
  have ha := squeeze_gap hm₀ (fun i d hd => b.cut hC hm hd hQ h hm' (by norm_num) hr)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr hm) hu) (zero_le_one.trans hH)
  have ha' := absorbed hE h₁ hb hu
  have h₃ : H*E ≤ u*N/10 := by
    linarith only [ha',h₁,mul_le_mul_of_nonneg_right hH (zero_le_one.trans h₁),he]
  apply le_of_mul_le_mul_left _ (show 0 < 1+H by linarith)
  linarith only [ha,ha',h₂,h₃,he,h₁]

theorem Scheme.step (p : Scheme C ε L) {n : ℕ} {D : ℝ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (s : State C n D) :
    State C (L*n) ((1-ε)*(L*D)) := by
  let u := D/n
  let N := L*n
  let E := ε*(u*N)
  have hu : 0 ≤ u := div_nonneg (zero_le_one.trans hD) (by positivity)
  have hun : u*n = D := div_mul_cancel₀ D (by positivity)
  have hh : u*N = L*D := by unfold N;rw [Nat.cast_mul,mul_left_comm,hun]
  have hE : E = ε*(L*D) := by unfold E;rw [hh]
  have hl : ε*L ≤ E := by
    rw [hE,←mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg p.e.le (Nat.cast_nonneg _)) hD
  have h₁ := p.c.trans (p.charge.trans hl)
  have he : E ≤ u*N/4 := by
    unfold E
    linarith only [mul_le_mul_of_nonneg_right p.small (show (0:ℝ) ≤ u*N by positivity)]
  have hs : L*(500*(C*D)^2) ≤ E^2 := by
    rw [hE]
    linarith only [mul_le_mul_of_nonneg_right p.mart (show 0 ≤ L*D^2 by positivity)]
  have h₂ : C*D ≤ E := by
    rw [hE,←mul_assoc]
    exact mul_le_mul_of_nonneg_right p.charge (zero_le_one.trans hD)
  have b := s.band p.c hu hun L (zero_lt_one.trans_le h₁) h₂ hs
  rw [show (1-ε)*(L*D) = u*N-E by rw [hE,hh]; ring]
  exact ⟨fun _ hm => p.bias b rfl h₁ hl he hm,
    fun _ hm _ _ hd => p.drift b rfl h₁ hl he hm hd,
    fun _ hm _ _ hd => b.second p.c hm hd he⟩

end Bounds.BasinMean
