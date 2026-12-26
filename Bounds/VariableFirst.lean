import Bounds.VariableTail

/-! The first prefix crossing the saving barrier. Before this time
every candidate prefix has paid at least the prescribed seed. -/

noncomputable section
namespace Bounds.Variable
open Density Real
open scoped Classical

def rate := 3/log (4/3)

theorem rate_eq : rate*β = 3/2 := by
  have h : log (4/3) = 2*β := by
    rw [log_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat]
    unfold β
    ring
  rw [rate,h]
  have := beta_pos
  field_simp

theorem rate_pos : 0 < rate := div_pos (by norm_num) (log_pos (by norm_num))

theorem rate_le : rate ≤ 30 := by
  linarith only [rate_eq,mul_le_mul_of_nonneg_left beta_lower rate_pos.le]

def Fast (C E : ℝ) (x : ℕ) :=
  ∃ a b e : ℕ, Trace x a b 1 e ∧ (e:ℝ) ≤ E ∧
    (a:ℝ)+b+C*size E (log x) < rate*log x

def Witness (A E L : ℝ) (x b : ℕ) :=
  ∃ a y e : ℕ, Trace x a b y e ∧ (e:ℝ) ≤ E ∧
    (a:ℝ)+b+1000*A*size E L < rate*L ∧
    barrier A E L (remain L b) ≤ (b:ℝ)/2-a

structure First (A E L : ℝ) (x a b y e : ℕ) : Prop where
  path : Trace x a b y e
  cap : (e:ℝ) ≤ E
  short : (a:ℝ)+b+1000*A*size E L < rate*L
  hit : barrier A E L (remain L b) ≤ (b:ℝ)/2-a
  before : ∀ j < b, ¬ Witness A E L x j

variable {A E L : ℝ} {x a b y e j i z f : ℕ}

theorem Fast.limit (hA : 1 ≤ A) (p : Fast (10000*A) E x) : E < log x := by
  obtain ⟨a,b,e,q,h,h'⟩ := p
  by_contra! hE
  have h₁ := log_nat_nonneg x
  have h₂ : log x ≤ size E (log x) := by
    rw [size,le_sqrt h₁ (mul_nonneg (h₁.trans hE) h₁),sq]
    exact mul_le_mul_of_nonneg_right hE h₁
  linarith only [h',Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b,h₁,
    mul_le_mul_of_nonneg_right rate_le h₁,mul_le_mul hA h₂ h₁ (zero_le_one.trans hA)]

theorem length_relation (p : Trace x a b 1 e) (hx : 0 < x) :
    rate*log x ≤ (a:ℝ)+b+(1+rate*log 3)*((b:ℝ)/2-a) := by
  have h := log_le_log (mul_pos (slope_pos _ _) (Nat.cast_pos.mpr hx)) p.lower
  rw [log_mul (slope_pos _ _).ne' (by positivity),slope_log,Nat.cast_one,log_one] at h
  have he := rate_eq
  unfold β at he
  linarith only [mul_le_mul_of_nonneg_left h rate_pos.le,congrArg (·*(b:ℝ)) he]

theorem size_mono (hE : 0 ≤ E) {l : ℝ} (hl : 0 ≤ l) (hL : L ≤ 2*l) :
    size E L ≤ 2*size E l := by
  have h : E*L ≤ 4*(E*l) := by
    linarith only [mul_le_mul_of_nonneg_left hL hE,mul_nonneg hE hl]
  calc
    _ ≤ √(4*(E*l)) := sqrt_le_sqrt h
    _ = _ := by rw [sqrt_mul (by norm_num),show √(4:ℝ) = 2 by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]; rfl

theorem Fast.initial (hA : 1 ≤ A) (hE : 1 ≤ E) (hx : 0 < x) (h₁ : log x ≤ L)
    (h₂ : L ≤ 2*log x) (h : Fast (10000*A) E x) : ∃ b, Witness A E L x b := by
  have hs := size_mono (zero_le_one.trans hE) (log_nat_nonneg x) h₂
  obtain ⟨a,b,e,p,he,hf⟩ := h
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hL : 0 ≤ L := (log_nat_nonneg x).trans h₁
  have hp := mul_nonneg hA' (show 0 ≤ size E (log x) from sqrt_nonneg _)
  have hq := mul_nonneg hA' (show 0 ≤ size E L from sqrt_nonneg _)
  refine ⟨b,a,1,e,p,he,?_,?_⟩
  · linarith only [hf,hp,mul_le_mul_of_nonneg_left hs hA',
      mul_le_mul_of_nonneg_left h₁ rate_pos.le]
  apply (barrier_upper hA' E L (remain L b)).trans
  have h₃ : 1+rate*log 3 ≤ 61 := by
    linarith only [mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)) rate_pos.le,rate_le]
  have h₄ : 0 ≤ 1+rate*log 3 := by
    have := rate_pos
    have := log_pos (by norm_num : (1:ℝ)<3)
    positivity
  by_contra! hc
  linarith only [hf,hp,mul_le_mul_of_nonneg_left hs hA',length_relation p hx,
    mul_le_mul_of_nonneg_left hc.le h₄,mul_le_mul_of_nonneg_right h₃ hq]

theorem Fast.first (hA : 1 ≤ A) (hE : 1 ≤ E) (hx : 0 < x) (h₁ : log x ≤ L)
    (h₂ : L ≤ 2*log x) (h : Fast (10000*A) E x) :
    ∃ a b y e, First A E L x a b y e := by
  have hp := h.initial hA hE hx h₁ h₂
  obtain ⟨a,y,e,p,he,hf,hb⟩ := Nat.find_spec hp
  exact ⟨a,Nat.find hp,y,e,p,he,hf,hb,fun _ hj => Nat.find_min hp hj⟩

theorem First.prior (p : First A E L x a b y e) (q : Trace x i j z f)
    (hi : i ≤ a) (hj : j < b) (hf : f ≤ e) :
    (j:ℝ)/2-i < barrier A E L (remain L j) := by
  by_contra! h
  apply p.before j hj
  refine ⟨i,z,f,q,(Nat.cast_le.mpr hf).trans p.cap,?_,h⟩
  linarith only [p.short,Nat.cast_le (α:=ℝ) |>.mpr hi,Nat.cast_le (α:=ℝ) |>.mpr hj.le]

theorem First.buffer (hA : 1000000 ≤ A) (hE : 1 ≤ E) (hL : 1 ≤ L)
    (p : First A E L x a b y e) :
    1000 ≤ remain L b ∧ 10*A*size E L ≤ remain L b := by
  have hA' : 0 ≤ A := by linarith
  have hs : 1 ≤ size E L := by
    rw [size,one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le hE hL
  have h₀ := mul_le_mul hA hs zero_le_one hA'
  have h₁ := (barrier_lower hA' (zero_le_one.trans hE)
    (zero_le_one.trans hL) (remain_le _ _)).trans p.hit
  have hb : 0 < b := by
    by_contra! hb'
    rw [Nat.eq_zero_of_le_zero hb',Nat.cast_zero] at h₁
    linarith only [h₀,h₁,Nat.cast_nonneg (α:=ℝ) a]
  obtain ⟨i,z,f,q,hi,hf⟩ := Price.cut p.path (Nat.sub_le b 1)
  have hh := (p.prior q hi (by omega) hf).trans_le (barrier_upper hA' _ _ _)
  rw [Nat.cast_sub hb,Nat.cast_one] at hh
  have h₂ : 3/2*(b:ℝ)+900*A*size E L ≤ rate*L := by
    linarith only [p.short,h₀,hh,Nat.cast_le (α:=ℝ) |>.mpr hi]
  have h₃ := mul_le_mul_of_nonneg_left h₂ beta_pos.le
  have h₄ := mul_le_mul_of_nonneg_right beta_lower
    (mul_nonneg hA' (zero_le_one.trans hs))
  unfold remain
  constructor <;> linarith only [h₀,h₃,h₄,congrArg (·*L) rate_eq]

end Bounds.Variable
