import Bounds.BasinAveragedBand

/-!
# A two-pass use of averaged prefix comparison

At a fixed short initial fraction, the comparison bounds conditional
bias, with a potentially large constant C. A second, much shorter
fraction now makes the first cost small. If the mean gap has barely
contracted, subadditivity forces a small loss on every possible
remaining block, making the second cost small as well.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter
open scoped Classical

def Cuts (Q : ℕ) (H : ℝ) (M : ℕ) : Prop :=
  ∀ m : ℕ, M ≤ m → ∀ i d : ℕ, d < 2^i → ∀ U V : ℝ,
      (∀ s : ℕ, s ≤ m/Q → avg s (fun x => max (gap s - inc i s d x) 0) ≤ U) →
      (∀ s : ℕ, s ≤ m/Q → loss (m-s) ≤ V) →
      gap m - avg m (inc i m d) ≤ 10000*U + H*V + 1

variable {C E u H R : ℝ} {m N Q M i d : ℕ}

theorem Band.gap_le (b : Band C N u E) (hm : m ≤ N) : gap m ≤ u*m+2*E := by
  have h := first_moment b.pos (b.high m hm 0 0 (by simp))
  simp only [inc_zero] at h
  have h' := (avg_mono m (fun x => le_max_left (score m x - (u*m+E)) 0)).trans h
  rw [avg_sub,avg_const,avg_gap] at h'
  linarith only [h']

theorem Band.loss_le (b : Band C N u E) (hm : m ≤ N) : loss m ≤ u*m-gap m+3*E := by
  have h := b.high m hm 0 0 (by simp)
  simp only [inc_zero] at h
  have h' : top m (u*m+2*E) ≤ E^2 := by
    apply le_trans _ h
    refine avg_mono m fun x => pow_le_pow_left₀ (le_max_right ..) (max_le_max ?_ le_rfl) 2
    linarith only [b.pos]
  exact (upper_loss b.pos (b.gap_le hm) h').trans_eq (by ring)

theorem Band.prefix_le (b : Band C N u E) (hC : 1 ≤ C) (hm : m ≤ N) (hd : d < 2^i) :
    avg m (fun x => max (gap m - inc i m d x) 0) ≤ (C+1)*u*m + 4*E := by
  have a := b.gap_le hm
  have h := first_moment b.pos (b.low m hm i d hd)
  let t := C*u*m+E
  have ht : 0 ≤ gap m + t := by
    have := b.pos
    have := b.slope
    have := zero_lt_one.trans_le hC
    exact add_nonneg (gap_nn _) (by unfold t; positivity)
  have hh (x : ℕ) : max (gap m-inc i m d x) 0 ≤
      (gap m+t)+max (-t-inc i m d x) 0 := by
    exact max_le (by linarith only [le_max_left (-t-inc i m d x) 0])
      (add_nonneg ht (le_max_right ..))
  apply le_trans (avg_mono m hh)
  rw [avg_plus,avg_const]
  unfold t
  linarith only [a,h]

theorem Band.second (b : Band C N u E) (hC : 1 ≤ C) (hm : m ≤ N) (hd : d < 2^i)
    (he : E ≤ (u*N)/4) :
    avg m (fun x => (inc i m d x)^2) ≤ (10*C*(u*N-E))^2 := by
  let g := u*m+E
  let h := -(C*u*m+E)
  apply le_trans (avg_mono m fun x => sq_sides (inc i m d x) g h)
  rw [avg_plus,avg_plus,avg_mul,avg_mul,avg_const]
  have hu := b.slope
  have hp := b.pos
  have hC' := zero_lt_one.trans_le hC
  have h₀ : u*N ≤ C*(u*N) := le_mul_of_one_le_left (by positivity) hC
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hm) hu
  have h₂ := mul_le_mul_of_nonneg_left h₁ hC'.le
  let w := C*(u*N-E)
  have hw : 0 ≤ w := by unfold w;exact mul_nonneg hC'.le (by linarith only [he,hp])
  have hw' : 3*C*(u*N) ≤ 4*w := by
    unfold w
    linarith only [mul_le_mul_of_nonneg_left he hC'.le]
  have hg : g^2 ≤ (2*w)^2 := pow_le_pow_left₀ (by unfold g; positivity)
    (by unfold g; linarith only [h₀,h₁,he,hw',hp]) 2
  have hh : h^2 ≤ (2*w)^2 := by
    unfold h
    rw [neg_sq]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [h₀,h₂,he,hw',hp]) 2
  have hE : E^2 ≤ w^2 := pow_le_pow_left₀ hp.le (by linarith only [h₀,he,hw',hp]) 2
  rw [show 10*C*(u*N-E)=10*w by unfold w;ring]
  have ht := b.high m hm i d hd
  have hl := b.low m hm i d hd
  change avg m (fun x => (max (inc i m d x - g) 0)^2) ≤ E^2 at ht
  change avg m (fun x => (max (h - inc i m d x) 0)^2) ≤ E^2 at hl
  linarith only [hg,hh,hE,ht,hl,sq_nonneg w]

theorem Band.cut (b : Band C N u E) (hC : 1 ≤ C) (hm : m ≤ N) (hd : d < 2^i)
    (hq : 1 ≤ Q) (hf : Cuts Q H M) (hM : M ≤ m)
    (hr : 0 ≤ R) (hr' : 10000*(C+1) ≤ R*Q) :
    gap m - avg m (inc i m d) ≤ R*(u*N) + H*(u*m-gap m) + (40000+5*H)*E + 1 := by
  have hh {s : ℕ} (hs : s ≤ m/Q) : s ≤ m := hs.trans (Nat.div_le_self ..)
  have h₁ (s : ℕ) (hs : s ≤ m/Q) :
      avg s (fun x => max (gap s-inc i s d x) 0) ≤ R*(u*N)/10000 + 4*E := by
    apply le_trans (b.prefix_le hC ((hh hs).trans hm) hd)
    have hu := b.slope
    have h₀ : (s:ℝ)*Q ≤ N := by exact_mod_cast ((Nat.le_div_iff_mul_le hq).mp hs).trans hm
    linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ R*u by positivity),
      mul_le_mul_of_nonneg_right hr' (show 0 ≤ u*s by positivity)]
  have h₂ (s : ℕ) (hs : s ≤ m/Q) : loss (m-s) ≤ u*m-gap m+5*E := by
    have h₀ := subadd s (m-s)
    rw [Nat.add_sub_of_le (hh hs)] at h₀
    have h₁' := b.loss_le ((Nat.sub_le m s).trans hm)
    rw [Nat.cast_sub (hh hs)] at h₁'
    linarith only [h₁',h₀,b.gap_le ((hh hs).trans hm)]
  linarith only [hf m hM i d hd _ _ h₁ h₂]

theorem squeeze_gap (hm : 0 < m) {t : ℝ}
    (h : ∀ i d : ℕ, d < 2^i → gap m - avg m (inc i m d) ≤ t) : gap m ≤ t := by
  have hh (k : ℕ) : k*(gap m-t) ≤ gap (k*m) := by
    induction k with
    | zero => simp [gap,mean,avg_const]
    | succ k ih =>
      rw [Nat.succ_mul,gap_split]
      have he : gap m-t ≤ avg (k*m) (fun d => avg m (inc (k*m) m d)) :=
        (avg_const (k*m) _).symm.le.trans (avg_local _ (fun d hd => by linarith only [h _ d hd]))
      push_cast
      linarith only [ih,he]
  by_contra! h'
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  obtain ⟨k,hk,hk'⟩ := μ_test (lt_add_of_pos_right μ (div_pos (sub_pos.mpr h') hp))
  have hs := hh k
  rw [mul_comm k m] at hs
  have ht := hs.trans (multiple m k)
  rw [add_mul,div_mul_eq_mul_div,←sub_lt_iff_lt_add',lt_div_iff₀ hp] at hk'
  unfold gap at ht hk'
  linarith only [hk',ht]

end Bounds.BasinMean
