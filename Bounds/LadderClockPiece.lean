import Bounds.LadderClockCap
import Bounds.LadderVariableLoss

/-!
# Direct control on one ordinary block

When M dominates log log x we may test at every reachable record.
Use a block about one third of the remaining logarithm, so both the
endpoint test and one additional shortcut bit fit in the interval.
-/

noncomputable section
namespace Bounds.Piece
open Real Density Variable Clock
open scoped Classical

variable {x y a b h e T i j : ℕ} {M L : ℝ}

def fund (M : ℝ) (x : ℕ) := rate*log x+10^9*√(M*log x)

theorem many (hm : 1≤M) (T : ℕ) (ht : (T:ℝ) ≤ exp M)
    (htall : 40000*M < log y) (hy : log y ≤ T)
    (p : Mark x a b y 0) (hb : a+b ≤ T) (hg : ¬ Dangerous M T x)
    (hk : 2*(h:ℝ) ≤ log y) (hk' : 10000*M ≤ h) :
    (ups h y:ℝ)-h/2 ≤ √(M*h) ∧ (ups h y:ℝ)-h/2 ≤ h/100 := by
  have hh : 0 < (h:ℝ) := by linarith only [hm,hk']
  have hy' : 0 < y := by
    by_contra! hj
    rw [Nat.eq_zero_of_le_zero hj,Nat.cast_zero,log_zero] at htall
    linarith only [htall,hm]
  have h₁ : h ≤ T := by exact_mod_cast (show (h:ℝ) ≤ T by linarith only [hh,hk,hy])
  have h₂ : T ≤ 2^h := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply ht.trans
    rw [←log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
    linarith only [hk',hm,mul_le_mul_of_nonneg_left log2_bounds.1 hh.le]
  have h₃ : 2*(2^h) ≤ y := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow]
    linarith only [hk,hm,hk',log2_bounds.2,mul_le_mul_of_nonneg_left log2_bounds.2 hh.le]
  have h₄ : ¬ High h (deviation M h) y :=
    fun hw => hg ⟨h,h₁,hk',h₂,a,b,y,0,p,hb,h₃,hw⟩
  have hp := le_of_not_gt h₄
  have h₅ : deviation M h * h = √(M*h) := by
    have h₀ := zero_le_one.trans hm
    unfold deviation
    calc
      _ = √(M/h) * √((h:ℝ)^2) := by rw [sqrt_sq hh.le]
      _ = _ := by
        rw [←sqrt_mul (by positivity)]
        congr 1
        field_simp
  have h₆ : √(M*h) ≤ (h:ℝ)/100 := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right hk' hh.le]⟩
  constructor <;> linarith only [hp,h₅,h₆,sqrt_nonneg (M*h)]

theorem take_time (p : Trace x a b y e) (hi : i ≤ a+b) :
    ∃ u v w f, Trace x u v w f ∧ f ≤ e ∧ u+v=i ∧ v ≤ b := by
  induction p generalizing i with
  | nil x => exact ⟨0,0,x,0,.nil _,le_rfl,by omega,le_rfl⟩
  | @up x a b y e p ih =>
    cases i with
    | zero => exact ⟨0,0,x,0,.nil _,by omega,rfl,by omega⟩
    | succ i =>
      obtain ⟨u,v,w,f,q,hf,ht,hv⟩ := ih (i:=i) (by omega)
      exact ⟨_,_,_,_,q.up,by omega,by omega,hv⟩
  | @down x a b y e p ih =>
    cases i with
    | zero => exact ⟨0,0,2*x,0,.nil _,by omega,rfl,by omega⟩
    | succ i =>
      obtain ⟨u,v,w,f,q,hf,ht,hv⟩ := ih (i:=i) (by omega)
      exact ⟨_,_,_,_,q.down,hf,by omega,by omega⟩

theorem during (hm : 1≤M) (T : ℕ) (ht : (T:ℝ) ≤ exp M)
    (htall : 40000*M < log y) (hy : log y ≤ T) (hy' : 0<y)
    (p : Mark x a b y 0) (hb : a+b ≤ T) (hg : ¬ Dangerous M T x)
    {w : ℕ} (q : Trace y i j w 0) (hk : 2*(j+1:ℝ) ≤ log y) :
    (i:ℝ)+j+rate*log w ≤ rate*log y+1000000*√(M*log y) := by
  have h₁ : M ≤ √(M*log y) := by
    apply le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith only [htall,hm]) (zero_le_one.trans hm)
  have h₂ : 2^j ≤ y := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    rw [←log_le_log_iff (by positivity) (by positivity),log_pow]
    linarith only [hk,mul_le_mul_of_nonneg_left log2_bounds.2 (Nat.cast_nonneg j),
      Nat.cast_nonneg (α:=ℝ) j]
  have h₃ : (i:ℝ)-j/2 ≤ 10001*√(M*log y) := by
    have hh := (Nat.cast_le (α:=ℝ)).mpr (Peak.ups_bound q rfl)
    have hh' : 2*(↑(j+1:ℕ):ℝ) ≤ log y := by push_cast; exact hk
    rcases le_total (↑(j+1:ℕ):ℝ) (10000*M) with hp|hp
    · have hv := (Nat.cast_le (α:=ℝ)).mpr (ups_le (j+1) y)
      linarith only [hp,hv,hh,h₁,hm,Nat.cast_nonneg (α:=ℝ) j]
    have hs := (many hm T ht htall hy p hb hg hh' hp).1
    have hv := sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (show (↑(j+1:ℕ):ℝ) ≤ log y by linarith only [hh',log_nat_nonneg y])
      (zero_le_one.trans hm))
    rw [Nat.cast_succ] at hs hv
    linarith only [hs,hv,h₁,hh,hm]
  have h₄ := Peak.run q (q.pos hy') (by omega) h₂
  linarith only [h₁,hm,h₄,mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans timescale.1),
    mul_le_mul_of_nonneg_right timescale.2 (sqrt_nonneg (M*log y))]

theorem descend (hx : 0 < x) (hh : 10000 ≤ (h:ℝ))
    (hx' : 2*(h:ℝ) ≤ log x)
    (p : Trace x a h y 0) (ha : (a:ℝ)-h/2 ≤ h/100) :
    ∃ i j z, Mark x i j z 0 ∧ j≤h ∧ log z+h/50 ≤ log x := by
  obtain ⟨i,j,z,f,q,hi,hj,hf,hsl⟩ := p.mark
  rw [Nat.eq_zero_of_le_zero hf] at q
  have h₁ : (i:ℝ) ≤ 2^h := by
    have hb : a≤h := by exact_mod_cast (show (a:ℝ)≤h by linarith only [ha,hh])
    exact_mod_cast hi.trans (hb.trans Nat.lt_two_pow_self.le)
  have h₂ : (2:ℝ)^h * 2^h ≤ x := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow]
    linarith only [hx',mul_le_mul_of_nonneg_left log2_bounds.2 (Nat.cast_nonneg h)]
  have h₃ : (i:ℝ) ≤ slope a h * x := by
    apply h₁.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (slope_pos _ _).le)
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (slope_floor _ _)
  have h₄ : (z:ℝ) ≤ 2*(slope a h * x) := by
    linarith only [q.upper,h₃,mul_le_mul_of_nonneg_right hsl (Nat.cast_nonneg x)]
  have hl := log_le_log (Nat.cast_pos.mpr (q.path.pos hx)) h₄
  rw [log_mul (by norm_num) (mul_pos (slope_pos _ _) (Nat.cast_pos.mpr hx)).ne',
    log_mul (slope_pos _ _).ne' (by positivity),slope_log] at hl
  have hv := beta_lower
  unfold β at hv
  refine ⟨i,j,z,q,hj,?_⟩
  linarith only [hl,hh,log2_bounds.2,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg h),
    mul_le_mul_of_nonneg_right ha (log_nonneg (by norm_num : (1:ℝ)≤3)),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3))
      (Nat.cast_nonneg h)]

end Bounds.Piece
