import Bounds.PriceFrame
import Bounds.PriceFlat
import Bounds.PriceWindow

/-! Count successful tests at the many distinct restart locations.
The conditional estimate is applied before choosing a path. -/

noncomputable section
namespace Bounds.Price
open Density Finset Filter
open Speed (sites bucket width span bucket_mono)
open scoped Classical

def choices (A w : ℕ) := range (A+2) ×ˢ range w

def trial (r c : ℝ) (n w i u v : ℕ) (s : ℕ × ℕ) (x : ℕ) : Prop :=
  Probe r (1/c) n w ((u+s.1)*n) (low r c n i u v+s.2) x

def Busy (r c : ℝ) (n A H w i u v x : ℕ) : Prop :=
  n ≤ 8*H*((choices A w).filter (fun s => trial r c n w i u v s x)).card

variable {r c : ℝ} {C A H D B z n a b i j u v m x w : ℕ} {f g : ℕ → ℕ}

private theorem location_inj (hr₀ : 0 ≤ r) (hc : 2 ≤ c) (hf : Monotone f) (hgm : Monotone g)
    (hlo : ∀ z ∈ sites f n i, u ≤ bucket n (f z) ∧ b ≤ start r c n z (f z) (g z)) :
    Set.InjOn (fun z => (bucket n (f z)-u, start r c n z (f z) (g z)-b)) (sites f n i) := by
  intro s hs t ht he
  have hs' := hlo s hs
  have ht' := hlo t ht
  have h20 := (mem_filter.mp (mem_coe.mp hs)).2.1
  have h20' := (mem_filter.mp (mem_coe.mp ht)).2.1
  rw [Prod.mk.injEq] at he
  rcases lt_trichotomy s t with h|h|h
  · have := frame_strict (n:=n) hr₀ hc h20 h (hf h.le) (hgm h.le) (by omega)
    omega
  · exact h
  · have := frame_strict (n:=n) hr₀ hc h20' h (hf h.le) (hgm h.le) (by omega)
    omega

theorem busy_of_sites (hr₀ : 0 ≤ r) (hc : 2 ≤ c) (hC : 2*c*(1+r) ≤ C) (hn : 14 ≤ n)
    (hm : (i+span C)*n ≤ m) (h : Marks r c x a m f g)
    (hs : n ≤ 8*H*(sites f n i).card)
    (hg : f ((i+span C)*n) ≤ f (i*n) + A*n) :
    Busy r c n A H (width C A*n) i (bucket n (f (i*n))) (bucket n (g (i*n))) x := by
  let v := bucket n (f (i*n))
  let b := low r c n i v (bucket n (g (i*n)))
  let loc (z : ℕ) := (bucket n (f z)-v, start r c n z (f z) (g z)-b)
  have hu (z : ℕ) (hz : z ∈ sites f n i) := frame_probe hr₀ hc hC hn hm h hz hg
  have hf : Set.InjOn loc (sites f n i) :=
    location_inj hr₀ hc h.mono h.gm fun z hz => ⟨(hu z hz).1,(hu z hz).2.2.1⟩
  apply hs.trans
  apply Nat.mul_le_mul_left
  rw [← card_image_of_injOn hf]
  apply card_le_card
  intro u hu'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu'
  obtain ⟨ha,ha',hb,hb',hp⟩ := hu z hz
  simp only [loc, v,b,choices,mem_filter,mem_product,mem_range,trial]
  rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hb]
  exact ⟨⟨by omega,by omega⟩,hp⟩

theorem many_busy (hr₀ : 0 ≤ r) (hc : 2 ≤ c) (hC : 2*c*(1+r) ≤ C) (hn : 14 ≤ n)
    (h : Marks r c x a ((m+span C)*n) f g) (ha : a ≤ B*m*n)
    (hs : m ≤ 8*H*((range m).filter (fun i => n ≤ 8*H*(sites f n i).card ∧
      f ((i+span C)*n) ≤ f (i*n)+A*n)).card) :
    Many B (8*H) m (Busy r c n A H (width C A*n)) x := by
  refine ⟨fun i => bucket n (f (i*n)), fun i => bucket n (g (i*n)), fun i j hij =>
    bucket_mono n (h.mono (Nat.mul_le_mul_right _ hij)), fun _ _ hij =>
    bucket_mono n (h.gm (Nat.mul_le_mul_right _ hij)), fun i => ?_, fun i => ?_, ?_⟩
  · exact Nat.div_le_of_le_mul ((Nat.sub_le ..).trans ((h.le _).trans (ha.trans_eq (Nat.mul_comm ..))))
  · exact Nat.div_le_of_le_mul ((Nat.sub_le ..).trans ((h.gl _).trans ((h.le _).trans (ha.trans_eq (Nat.mul_comm ..)))))
  apply hs.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hs,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,busy_of_sites hr₀ hc hC hn (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (mem_range.mp hi).le _)) h hs hg⟩

private theorem busy_mod (hr₀ : 0 ≤ r) :
    Busy r c n A H w i u v (x%2^(low r c n i u v+2*w)) ↔ Busy r c n A H w i u v x := by
  have he : ∀ s ∈ choices A w,
      trial r c n w i u v s (x%2^(low r c n i u v+2*w)) ↔ trial r c n w i u v s x := by
    intro s hs
    have := mem_range.mp (mem_product.mp hs).2
    exact probe_mod hr₀ (by omega)
  unfold Busy
  rw [filter_congr he]

private theorem markov {N K Z : ℕ} {I : Type} {s : Finset I} {R : ℝ}
    (Q : I → ℕ → Prop) (h : ∀ i ∈ s, mass N (Q i) ≤ R) :
    (K:ℝ)*mass N (fun x => K ≤ Z * (s.filter (fun i => Q i x)).card) ≤
      (Z:ℝ)*((s.card:ℝ)*R) := by
  rw [mass_eq,mul_sum]
  calc
    _ ≤ ∑ x ∈ range N, (Z:ℝ) * ∑ i ∈ s, (if Q i x then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro x _
      rw [sum_boole]
      split
      next h => rw [mul_one]; exact_mod_cast h
      rw [mul_zero]
      positivity
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (sum_le_card_nsmul s _ R fun i hi => (mass_eq N (Q i)) ▸ h i hi)
      rw [nsmul_eq_mul]

private theorem busy_mass (hr₀ : 0 ≤ r) (hc : 2 ≤ c) (hp : 1/c < μ r) (W : ℕ) (hw : 0 < W)
    (hH : 0 < H) (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i u v x, mass (2^(2*(W*n)))
      (fun y => Busy r c n A H (W*n) i u v (x+2^(low r c n i u v)*y)) ≤ (2:ℝ)^(2*(W*n))*ε := by
  let K : ℝ := 8*H*((A:ℝ)+2)*W*1001*1001
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [cheap_window r hr₀ (one_div_pos.mpr (by linarith)) hp W (div_pos he hk),
    eventually_ge_atTop 1] with n hwin hn i u v x
  let Q := fun s y => trial r c n (W*n) i u v s (x+2^(low r c n i u v)*y)
  let R := 1001*(1001*((2:ℝ)^(2*(W*n)) * (ε/K)))
  have h : ∀ s ∈ choices A (W*n), mass (2^(2*(W*n))) (Q s) ≤ R := by
    intro s hs
    have hj := mem_range.mp (mem_product.mp hs).2
    unfold Q trial R
    exact probe_mass hr₀ hwin _ _ (Nat.le_add_right ..) (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast hn)
  apply le_trans (markov (Z:=8*H) Q h)
  rw [choices,card_product,card_range,card_range]
  unfold R
  push_cast
  apply le_of_eq
  field_simp
  unfold K
  ring

theorem busy_rare (hr₀ : 0 ≤ r) (hc : 2 ≤ c) (hp : 1/c < μ r) (C A B : ℕ) (hH : 0 < H) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ᶠ D : ℕ in atTop,
      mass (2^D) (Many B (8*H) m (Busy r c n A H (width C A*n))) ≤
        (2:ℝ)^D * Real.exp (-t*m) := by
  let W := width C A
  have hw : 0 < W := by unfold W width; omega
  obtain ⟨ε,t,he,ht,hr⟩ := many_rare B (8*H) (2*W+7) (by omega) (by omega)
  refine ⟨t,ht,?_⟩
  filter_upwards [busy_mass hr₀ hc hp W hw hH A he, eventually_ge_atTop 1] with n hn hpos m
  filter_upwards [eventually_ge_atTop (m*n+ticks r c (B*m*n) (B*m*n)+2*(W*n))] with D hD
  apply hr m _ D _ (low r c n) _ _ (fun _ _ _ _ => busy_mod hr₀) hn
  · intro i hi u hu v hv
    exact (Nat.add_le_add_right ((Nat.sub_le ..).trans (Nat.add_le_add
      (Nat.mul_le_mul_right _ hi.le) (ticks_mono hr₀ hc (Nat.mul_le_mul_right _ hu)
        (Nat.mul_le_mul_right _ hv)))) _).trans hD
  intro i j u v a b hij huv hab
  have h := Nat.mul_le_mul_right n hij
  have := ticks_mono hr₀ hc (Nat.mul_le_mul_right n huv) (Nat.mul_le_mul_right n hab)
  unfold low
  rw [add_mul,add_mul,mul_assoc 2 W] at h
  omega

end Bounds.Price
