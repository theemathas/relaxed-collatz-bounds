import Bounds.ProgressionTest
import Bounds.LadderPriceLowerCut

/-! Prefixes forced by the binary suffix of all ones. No signed
trajectory or negative input is needed. Transport a strict upper
bound through the trace in parallel with its linear lower bound. -/

noncomputable section
namespace Bounds.Progression
open Density Real

variable {x a b y z e B M h T i j f : ℕ} {r t p D : ℝ}

theorem ceiling (q : Trace x a b y e) {s : ℕ} (hs : x < 2^b*s) : y < 3^a*s := by
  induction q generalizing s with
  | nil =>
    simp only [pow_zero,one_mul] at hs ⊢
    exact hs
  | @up x a b y e q ih =>
    rw [pow_succ,mul_assoc]
    apply ih
    rw [mul_left_comm]
    omega
  | @down x a b y e q ih =>
    rw [pow_succ',mul_assoc] at hs
    exact ih (by omega)

theorem full (q : Trace (start B y) a b z e) (hb : b ≤ B) :
    1 ≤ slope a b := by
  let s := 2^(B-b)*(y+1)
  have h₁ : start B y + 1 = 2^b*s := by
    unfold start s
    rw [Nat.sub_add_cancel (by positivity : 0 < 2^B*(y+1)),←mul_assoc,←pow_add,
      Nat.add_sub_of_le hb]
  have h₂ : (z:ℝ)+1 ≤ 3^a*(s:ℝ) := by exact_mod_cast ceiling q (show start B y < 2^b*s by omega)
  have h₃ : slope a b*((start B y:ℝ)+1) = 3^a*(s:ℝ) := by
    have hh : (start B y:ℝ)+1 = 2^b*(s:ℝ) := by exact_mod_cast h₁
    rw [hh,Density.slope]
    field_simp
  linarith only [h₂,h₃,q.lower]

def extra := 1/log 2 + 1/log 3

theorem extra_pos : 0 < extra := by
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  unfold extra
  positivity

theorem forced (q : Trace (start B y) a b z e) (hs : slope a b ≤ 1/2) :
    B ≤ b ∧ extra*(B:ℝ)*log 2 ≤ a+(b:ℝ) := by
  have hb : B ≤ b := by
    by_contra! h
    linarith only [full q h.le,hs]
  obtain ⟨i,w,f,p,hi,_⟩ := Price.cut q hb
  have h₁ := log_nonneg (full p le_rfl)
  rw [slope_log] at h₁
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  refine ⟨hb,?_⟩
  have he : extra*(B:ℝ)*log 2 = (B:ℝ)+B*log 2/log 3 := by
    unfold extra
    field_simp
  rw [he]
  have h : (B:ℝ)*log 2/log 3 ≤ i := (div_le_iff₀ h₃).mpr (by linarith only [h₁])
  linarith only [h,Nat.cast_le (α:=ℝ) |>.mpr hi,Nat.cast_le (α:=ℝ) |>.mpr hb]

structure Setting (D r t p : ℝ) : Prop where
  rate : 0 < D
  charge : 0 ≤ r
  price : 0 ≤ t
  rel : (1+D*log 3)*t = r
  step : D*log 2 < 1+p*(1+D*log 3)
  up : 0 ≤ p
  gain : 0 < drift p

theorem Setting.rest (s : Setting D r t p) (hh : 0 < h)
    (htime : D*log 2 ≤ (1+p-D*drift p)*h) (hx : 0 < start B y)
    (good : ¬ Bad t p B h T y)
    (m : Mark (start B y) a b z e) (hb : B ≤ b)
    (q : Trace z i j 1 f) (hT : a+b+i+j ≤ T) :
    D*(log z - (h+1:ℝ)*log 2) ≤ (i:ℝ)+j+r*f := by
  have hz := m.path.pos hx
  have hg : ¬ Hit (Price.Cut t p h) (i+j) (2^h) z := by
    rintro ⟨u,v,w,g,k,hk,h₁,h₂⟩
    exact good ⟨_,_,_,_,m.append k,by omega,by omega,h₁,h₂⟩
  simpa using Price.lower_remaining s.charge s.price s.rate le_rfl s.rel
    s.step.le s.up s.gain hh htime hz hg (.nil z) q (by omega)

theorem Setting.total (s : Setting D r t p) (hh : 0 < h)
    (htime : D*log 2 ≤ (1+p-D*drift p)*h) (hx : 2 ≤ start B y)
    (good : ¬ Bad t p B h T y)
    (q : Trace (start B y) a b 1 e) (hT : a+b ≤ T) :
    D*(log (start B y) - (h+3:ℝ)*log 2) + extra*B*log 2 ≤
      (a:ℝ)+b+r*e := by
  have hx' : (2:ℝ) ≤ start B y := by exact_mod_cast hx
  have hs : slope a b ≤ 1/2 := by
    have h₀ := q.lower
    rw [Nat.cast_one] at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_left hx' (slope_pos a b).le]
  obtain ⟨i,j,z,f,u,v,g,m,t,rfl,rfl,rfl,hl,hu⟩ :=
    q.first (by norm_num : (1:ℝ)/2 < 1) hs
  obtain ⟨hb,h₁⟩ := forced m.path hu
  have h₂ := s.rest hh htime (by omega : 0 < start B y) good m hb t (by omega)
  have hx₀ : (0:ℝ) < start B y := by linarith only [hx']
  have h₃ := log_le_log (mul_pos (slope_pos i j) hx₀) m.path.lower
  rw [log_mul (slope_pos _ _).ne' hx₀.ne'] at h₃
  have h₄ := log_le_log (by norm_num : (0:ℝ)<1/2) hl.le
  rw [log_div (by norm_num) (by norm_num),log_one,
    log_mul (by norm_num) (slope_pos _ _).ne'] at h₄
  push_cast
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ s.rate.le,
    mul_le_mul_of_nonneg_left h₄ s.rate.le,mul_nonneg s.charge (Nat.cast_nonneg f)]

end Bounds.Progression
