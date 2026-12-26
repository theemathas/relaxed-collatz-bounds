import Bounds.PriceMeanTrace
import Bounds.TradeMinimum

/-! The cost of a prescribed prefix changes discretely depending
on whether the fixed positive residue can already reach one. -/
noncomputable section
namespace Bounds.Prefix
open Real Density Trade

variable {d E a b z e : ℕ} {r : ℝ}

structure Growth (d E : ℕ) (r : ℝ) : Prop where
  pos : 0 < d
  base : log 3 ≤ r
  control : ∀ {a b z e}, Trace d a b z e → e ≤ E → (b:ℝ)*log 2 ≤ log d + a*r

private lemma grow {x : ℕ} (q : Trace x a b z e) (hx : 0 < x) (he : e ≤ E)
    (hu : ∀ w : ℕ, 0 < w → Feasible x w E → log (3*w+1:ℕ) ≤ log w + r) :
    log z + b*log 2 ≤ log x + a*r := by
  induction q generalizing E with
  | nil => simp
  | @up x a b y e p ih =>
    have h := ih (E:=e) (by omega) le_rfl (by
      intro w hw h
      obtain ⟨i,j,f,k,hf⟩ := h
      exact hu w hw ⟨_,_,_,.up k,by omega⟩)
    have h₁ := hu x hx ⟨0,0,0,.nil _,by omega⟩
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [h,h₁]
  | @down x a b y e p ih =>
    have hp : 0 < x := by omega
    have h := ih hp he (by
      intro w hw h
      obtain ⟨i,j,f,k,hf⟩ := h
      exact hu w hw ⟨_,_,_,.down k,hf⟩)
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),Nat.cast_add,Nat.cast_one]
    linarith only [h]

theorem universal (hd : 0 < d) (E : ℕ) : Growth d E (2*log 2) := by
  refine ⟨hd,?_,?_⟩
  · have h := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2*2)
    rw [log_mul (by norm_num) (by norm_num)] at h
    linarith
  intro a b z e p he
  have h := grow (r:=2*log 2) p hd he (by
    intro w hw _
    have h₁ : ((3*w+1:ℕ):ℝ) ≤ (w:ℝ)*(2*2) := by exact_mod_cast (show 3*w+1 ≤ w*(2*2) by omega)
    have h₂ := log_le_log (by positivity) h₁
    rw [log_mul (by positivity) (by norm_num),log_mul (by norm_num) (by norm_num)] at h₂
    linarith)
  exact le_trans (le_add_of_nonneg_left (log_nat_nonneg z)) h

theorem blocked (hd : 0 < d) (hf : ¬ Feasible d 1 E) : Growth d E (log (7/2)) := by
  refine ⟨hd,log_le_log (by norm_num) (by norm_num),?_⟩
  intro a b z e p he
  have h := grow (r:=log (7/2)) p hd he (by
    intro w hw h
    have h₂ : 2 ≤ w := by
      by_contra! hn
      have hw₁ : w=1 := by omega
      exact hf (hw₁ ▸ h)
    have hw' : (2:ℝ) ≤ w := by exact_mod_cast h₂
    rw [← log_mul (by positivity) (by norm_num)]
    apply log_le_log (by positivity)
    push_cast
    linarith only [hw'])
  exact le_trans (le_add_of_nonneg_left (log_nat_nonneg z)) h

def fraction (r : ℝ) := log 2/r

theorem Growth.rpos (s : Growth d E r) : 0 < r :=
  lt_of_lt_of_le (log_pos (by norm_num : (1:ℝ)<3)) s.base

theorem Growth.step (s : Growth d E r) : fraction r*log 3 ≤ log 2 := by
  rw [fraction,div_mul_eq_mul_div,div_le_iff₀ s.rpos]
  exact mul_le_mul_of_nonneg_left s.base (log_nonneg (by norm_num))

variable {M y x : ℕ}

theorem Growth.prefix (s : Growth d E r) (q : Trace x a b z e)
    (hx : x ≡ d [MOD 2^M]) (hb : b ≤ M) (he : e ≤ E) :
    fraction r*b-log d/r ≤ a := by
  obtain ⟨i,w,f,t,hi,hf,_⟩ := Price.trim q
  obtain ⟨u,p,_⟩ := t.transfer d (hx.of_dvd (pow_dvd_pow _ hb))
  apply le_trans _ (Nat.cast_le.mpr hi)
  rw [fraction,div_mul_eq_mul_div,←sub_div,div_le_iff₀ s.rpos]
  linarith only [s.control p (hf.trans he)]

def barrier (d M : ℕ) (r : ℝ) :=
  exp (((fraction r)*log 3-log 2)*M-log d)

theorem Growth.guard (s : Growth d E r) (q : Trace x a b z e)
    (hx : x ≡ d [MOD 2^M]) (hb : b ≤ M) (he : e ≤ E) :
    barrier d M r ≤ slope a b := by
  rw [barrier,← le_log_iff_exp_le (slope_pos ..),slope_log]
  have h : log d/r*log 3 ≤ log d := by
    rw [div_mul_eq_mul_div,div_le_iff₀ s.rpos]
    exact mul_le_mul_of_nonneg_left s.base (log_nat_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_right (s.prefix q hx hb he)
    (log_nonneg (by norm_num : (1:ℝ)≤3))
  have h₂ := mul_le_mul_of_nonpos_left (Nat.cast_le (α:=ℝ) |>.mpr hb)
    (sub_nonpos.mpr s.step)
  linarith only [h,h₁,h₂]

end Bounds.Prefix
