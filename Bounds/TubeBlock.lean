import Bounds.TubeChain
import Bounds.BasinTubeBand
import Bounds.BasinTubeCorrect

/-! Pin the endpoint count of each block with a short correction.
Its length is paid in full even if only one continuation works. -/
noncomputable section
namespace Bounds.Tube
open Density BasinMean Real Filter Finset
open scoped Classical

variable {i d x b h : ℕ} {p q ε e : ℝ}

def Correct (h : ℕ) : Prop :=
  ∀ i d t : ℕ, 5*t ≤ 3*h → ∃ j < 2^h, BasinMean.count i h d j = t

lemma pin (hp : 0≤p) (hp' : p≤1/2) (he : -1≤e) (he' : e≤0)
    (hh : 20≤h) (hs : Correct h) (hq : (p-q)*b ≤ h/20)
    (hx : q*b < (BasinMean.count i b d x:ℝ) ∧ (BasinMean.count i b d x:ℝ) ≤ p*b) :
    ∃ y < 2^h, -1 ≤ e + delta p i d (b+h) (x+2^b*y) ∧
      e + delta p i d (b+h) (x+2^b*y) ≤ 0 := by
  let t := p*h - e - delta p i d b x
  have ht : 0 ≤ t := by
    unfold t delta
    linarith only [he',hx.2,mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) h)]
  have ht' : 5*t ≤ 3*h := by
    unfold t delta
    linarith only [he,hx.1,hq,mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) h),
      (show (20:ℝ) ≤ h by exact_mod_cast hh)]
  have h₁ := Nat.floor_le ht
  have h₂ := Nat.lt_floor_add_one t
  have hv : 5*⌊t⌋₊ ≤ 3*h := by
    exact_mod_cast (show (5:ℝ)*⌊t⌋₊ ≤ 3*h by linarith only [ht',h₁])
  obtain ⟨y,hy,hu⟩ := hs (i+b) (d+2^i*x) _ hv
  refine ⟨y,hy,?_⟩
  rw [append]
  simp only [t,delta,hu] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

lemma budget (hp : 0≤p) (he : 0<ε) (hb : h*log 2 ≤ b*(ε/2)) :
    (2:ℝ)^(b+h)*exp (((b+h:ℕ):ℝ)*(envelope p-ε)) ≤
    2^b*exp (b*(envelope p-ε/2)) := by
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp,log_exp]
  push_cast
  linarith only [hb,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) h) (envelope_nonpos hp),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) he.le]

lemma single {P : ℕ → Prop} {N j : ℕ} (hj : j<N) (hp : P j) :
    1 ≤ mass N P := by
  unfold mass
  rw [Nat.one_le_cast]
  exact Finset.card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hp⟩⟩

lemma block (hp : 0≤p) (hp' : p≤1/2) (he : 0<ε)
    (hh : 20≤h) (hs : Correct h) (hq : (p-q)*b ≤ h/20) (hb : h*log 2 ≤ b*(ε/2))
    (hc : ∀ i d : ℕ, d < 2^i →
      (2:ℝ)^b*exp (b*(envelope p - ε/2)) ≤
        mass (2^b) (fun x => q*b < (BasinMean.count i b d x:ℝ) ∧
          (BasinMean.count i b d x:ℝ) ≤ p*b)) :
    Block p (envelope p-ε) (b+h) := by
  intro i d hd e h₁ h₂
  apply le_trans (budget hp he hb)
  rw [←mul_one ((2:ℝ)^b*exp _)]
  refine many (by norm_num) (hc i d hd) ?_
  intro x _ hx
  obtain ⟨y,hy,hw⟩ := pin hp hp' h₁ h₂ hh hs hq hx
  exact single hy hw

theorem choose (hp : 0<p) (hu : p≤μ) (he : 0<ε) :
    ∃ m : ℕ, 0 < m ∧ Block p (envelope p-ε) m := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (log 2/(ε/2))
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hv : (0:ℝ) < Q := lt_trans (by positivity) hQ
  have hv' : 0 < Q := by exact_mod_cast hv
  rw [div_lt_iff₀ (half_pos he)] at hQ
  let q := max 0 (p-1/(20*Q:ℝ))
  have hq : q < p := max_lt hp (sub_lt_self p (by positivity))
  have hq' : (p-q)*Q ≤ 1/20 := by
    have hw : p-q ≤ 1/(20*Q:ℝ) := by
      linarith only [show p-1/(20*Q:ℝ) ≤ q from le_max_right ..]
    exact (mul_le_mul_of_nonneg_right hw hv.le).trans (by field_simp; norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (band (le_max_left _ _) hq hu (half_pos he))
  obtain ⟨h,hs,hh,hn⟩ := (corrective.and
    ((eventually_ge_atTop 20).and (eventually_ge_atTop N))).exists
  refine ⟨Q*h+h,by omega,block hp.le (hu.trans μ_half) he hh hs ?_ ?_
    (hN (Q*h) (hn.trans (Nat.le_mul_of_pos_left h hv')))⟩
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α:=ℝ) h)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hQ.le (Nat.cast_nonneg (α:=ℝ) h)]

#print axioms choose
end Bounds.Tube
