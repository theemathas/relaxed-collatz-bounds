import Bounds.BasinAveraged
import Bounds.BasinMeanScale

/-!
# Conditional martingale bounds for the averaged comparison

We propagate the state for every length up to the current horizon.
For the next horizon, charges of D and CD per block absorb the
two possible conditional drifts. A shorter partial block adds at
most one charge. These estimates hold after every conditioning.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Filter
open scoped Classical

structure State (C : ℝ) (n : ℕ) (D : ℝ) : Prop where
  bias : ∀ m ≤ n, gap m ≤ D
  drift : ∀ m ≤ n, ∀ i d : ℕ, d < 2^i → -(C*D) ≤ avg m (inc i m d)
  sq : ∀ m ≤ n, ∀ i d : ℕ, d < 2^i → avg m (fun x => (inc i m d x)^2) ≤ (10*C*D)^2

variable {C D σ g u : ℝ} {n m i d : ℕ}

theorem inc_add (i m n d x y : ℕ) :
    inc i (m+n) d (x+2^m*y) = inc i m d x + inc (i+m) n (d+2^i*x) y := by
  have h := score_add i (m+n) d (x+2^m*y)
  rw [←add_assoc,show d+2^i*(x+2^m*y)=d+2^i*x+2^(i+m)*y by rw [pow_add];ring,
    score_add,score_add] at h
  linarith only [h]

theorem digits_lt (h : d < 2^i) {x : ℕ} (hx : x < 2^m) : d+2^i*x < 2^(i+m) := by
  rw [pow_add]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hx))
  rw [Nat.mul_succ]
  omega

theorem inc_zero (m x : ℕ) : inc 0 m 0 x = score m x := by
  simp [inc,score,count]

theorem inc_abs (i m d x : ℕ) : |inc i m d x| ≤ m := by
  unfold inc
  rw [abs_le]
  have h := mul_le_mul_of_nonneg_right μ_half (Nat.cast_nonneg (α:=ℝ) m)
  have h' : (count i m d x:ℝ) ≤ m := by exact_mod_cast count_bound i m d x
  constructor <;> linarith only [h,h',Nat.cast_nonneg (α:=ℝ) (count i m d x),
    mul_nonneg μ_nonneg (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) m]

theorem initial_state (hc : 1 ≤ C) (n : ℕ) : State C n n := by
  have h₀ : (n:ℝ) ≤ C*n := le_mul_of_one_le_left (by positivity) hc
  refine ⟨fun m hm => (gap_le m).trans (by exact_mod_cast hm),?_,?_⟩
  · intro m hm i d _
    rw [←avg_const m (-(C*n))]
    exact avg_mono m fun x => le_trans (neg_le_neg
      ((Nat.cast_le (α:=ℝ) |>.mpr hm).trans h₀)) (abs_le.mp (inc_abs ..)).1
  intro m hm i d _
  rw [←avg_const m ((10*C*n)^2)]
  apply avg_mono
  intro x
  rw [←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (inc_abs ..).trans ((Nat.cast_le (α:=ℝ) |>.mpr hm).trans
    (by linarith only [h₀,Nat.cast_nonneg (α:=ℝ) n]))

private theorem one_piece (s : State C n D)
    (hσ : σ^2=1) (hg : 0 ≤ g) (hg' : g ≤ C*D) (hm : m ≤ n)
    (hd : d < 2^i) (hl : σ*avg m (inc i m d) ≤ g) (t : ℝ) :
    avg m (fun x => (max (t+(σ*inc i m d x-g)) 0)^2) ≤
      (max t 0)^2 + 500*(C*D)^2 := by
  apply drift_sq
  · rw [avg_sub,avg_const,avg_mul]
    exact sub_nonpos.mpr hl
  have h : avg m (fun x => (σ*inc i m d x)^2) ≤ (10*C*D)^2 := by
    simpa only [mul_pow,hσ,one_mul] using s.sq m hm i d hd
  apply le_trans (diff_sq m _ g h)
  linarith only [pow_le_pow_left₀ hg hg' 2,sq_nonneg (C*D)]

private theorem band (s : State C n D)
    (hσ : σ^2=1) (hg : 0 ≤ g) (hg' : g ≤ C*D) (hu : 0 ≤ u) (he : u*n=g)
    (hl : ∀ m ≤ n, ∀ i d : ℕ, d < 2^i → σ*avg m (inc i m d) ≤ g)
    (hd : d < 2^i) (L : ℕ) (hm : m ≤ L*n) :
    avg m (fun x => (max (σ*inc i m d x - (u*m+g)) 0)^2) ≤ L*(500*(C*D)^2) := by
  induction L generalizing m with
  | zero =>
    have h : m=0 := by simpa using hm
    subst m
    have hz (x : ℕ) : inc i 0 d x = 0 := by
      have hx : count i 0 d x = 0 := Nat.eq_zero_of_le_zero (count_bound ..)
      simp [inc,hx]
    simp [hz,max_eq_right (neg_nonpos.mpr hg),avg_const]
  | succ L ih =>
    rcases le_or_gt m n with h|h
    · have ha := one_piece s hσ hg hg' h hd (hl m h i d hd) (-(u*m))
      rw [max_eq_right (neg_nonpos.mpr (by positivity))] at ha
      simp_rw [show ∀ z : ℝ, z-(u*m+g)=-(u*m)+(z-g) from fun _ => by ring]
      rw [Nat.cast_succ]
      linarith only [ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sq_nonneg (C*D))]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' h.le
    rw [Nat.succ_mul] at hm
    rw [avg_split]
    have step (x : ℕ) (hx : x < 2^a) :
        avg n (fun y => (max (σ*inc i (a+n) d (x+2^a*y)-(u*↑(a+n:ℕ)+g)) 0)^2) ≤
        (max (σ*inc i a d x-(u*a+g)) 0)^2 + 500*(C*D)^2 := by
      have hd' := digits_lt hd hx
      apply le_trans _ (one_piece s hσ hg hg' le_rfl hd' (hl n le_rfl _ _ hd')
        (σ*inc i a d x-(u*a+g)))
      apply avg_mono
      intro y
      rw [inc_add,Nat.cast_add,mul_add u,he]
      exact le_of_eq (by ring_nf)
    apply le_trans (avg_local a step)
    rw [avg_plus,avg_const,Nat.cast_succ]
    linarith only [ih (m:=a) (by omega)]

structure Band (C : ℝ) (N : ℕ) (u E : ℝ) : Prop where
  pos : 0 < E
  slope : 0 ≤ u
  high : ∀ m ≤ N, ∀ i d : ℕ, d < 2^i →
    avg m (fun x => (max (inc i m d x - (u*m+E)) 0)^2) ≤ E^2
  low : ∀ m ≤ N, ∀ i d : ℕ, d < 2^i →
    avg m (fun x => (max (-(C*u*m+E) - inc i m d x) 0)^2) ≤ E^2

theorem State.band (s : State C n D) (hc : 1 ≤ C) (hu : 0 ≤ u) (he : u*n=D)
    (L : ℕ) {E : ℝ} (hp : 0 < E) (hg : C*D ≤ E) (hs : L*(500*(C*D)^2) ≤ E^2) :
    Band C (L*n) u E := by
  have hD : 0 ≤ D := he ▸ by positivity
  have hC := zero_lt_one.trans_le hc
  have hc' : D ≤ C*D := le_mul_of_one_le_left hD hc
  refine ⟨hp,hu,?_,?_⟩
  · intro m hm i d hd
    have hb := BasinMean.band s (by norm_num : (1:ℝ)^2=1) hD hc' hu he
      (fun a ha i d _ => by rw [one_mul]; exact (upper ..).trans (s.bias a ha)) hd L hm
    apply le_trans _ (hb.trans hs)
    refine avg_mono m fun x => pow_le_pow_left₀ (le_max_right ..) (max_le_max ?_ le_rfl) 2
    linarith only [hc',hg]
  intro m hm i d hd
  have hb := BasinMean.band s (by norm_num : (-1:ℝ)^2=1) (by positivity : 0 ≤ C*D)
    le_rfl (by positivity : 0 ≤ C*u) (by rw [mul_assoc,he])
    (fun a ha i d h => by linarith only [s.drift a ha i d h]) hd L hm
  apply le_trans _ (hb.trans hs)
  refine avg_mono m fun x => pow_le_pow_left₀ (le_max_right ..) (max_le_max ?_ le_rfl) 2
  linarith only [hg]

end Bounds.BasinMean
