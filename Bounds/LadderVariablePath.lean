import Bounds.LadderVariableJourney
import Bounds.DensityOrdinary

/-! Assemble the initial saving, ordinary descent, and terminal path. -/

noncomputable section
namespace Bounds.Variable
open Real Density Finset
open scoped Classical

variable {A E L M S : ℝ} {x m u T : ℕ}

def Terminal (A : ℝ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∀ y : ℕ, 0 < y → log y ≤ 30000*M →
    ∃ a b e, Trace y a b 1 e ∧ (a:ℝ)+b ≤ A*M^2

theorem terminal : ∃ A : ℝ, 1 ≤ A ∧ Terminal A := by
  obtain ⟨K,hK⟩ := quadratic_within
  let A := ((K:ℝ)+1)*600000^2
  have ha : 1 ≤ A := by
    unfold A
    linarith only [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨A,ha,?_⟩
  intro M hm y hy hl
  by_cases h : y = 1
  · subst y
    exact ⟨_,_,_,.nil _,by simp; unfold A; positivity⟩
  obtain ⟨a,b,q,hq⟩ := hK y (by omega)
  obtain ⟨e,p⟩ := trace_of_runs q
  refine ⟨a,b,e,p,?_⟩
  have hlog : 1/20 ≤ log 2 := by
    have hb := beta_lower
    unfold β at hb
    linarith only [hb,log_nonneg (by norm_num : (1:ℝ)≤3)]
  have h₁ : (2:ℝ)^(Nat.log 2 y) ≤ y := by exact_mod_cast Nat.pow_log_le_self 2 hy.ne'
  have h₂ := log_le_log (by positivity) h₁
  rw [log_pow] at h₂
  have h₃ : (Nat.log 2 y:ℝ) ≤ 600000*M := by
    linarith only [hl,h₂,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (Nat.log 2 y))]
  calc
    _ ≤ (K:ℝ)*(Nat.log 2 y:ℝ)^2 := by exact_mod_cast hq
    _ ≤ ((K:ℝ)+1)*(600000*M)^2 := by gcongr; linarith
    _ = A*M^2 := by unfold A; ring

def Success (E S : ℝ) (x : ℕ) : Prop :=
  ∃ a b e, Trace x a b 1 e ∧ (e:ℝ) ≤ E ∧ (a:ℝ)+b+S ≤ rate*log x

theorem Success.weaken {S' E' : ℝ} (h : Success E S x) (he : E ≤ E') (hs : S' ≤ S) :
    Success E' S' x := by
  obtain ⟨a,b,e,p,hf,hc⟩ := h
  exact ⟨a,b,e,p,hf.trans he,(add_le_add_right hs _).trans hc⟩

theorem complete (fin : Terminal A) (ha : 1 ≤ A)
    (hm : 1 ≤ M) (hs : 0 ≤ S) (hl : 0 ≤ L)
    (hT : 30*L ≤ T) (ht : (T:ℝ) ≤ exp M)
    (hb : 200 ≤ ((340*m^2*u:ℕ):ℝ)) (hb' : 4*((340*m^2*u:ℕ):ℝ) ≤ L)
    (he : (u:ℝ)+A*M^2 ≤ E)
    (had : 30+100000*√(M*L)+A*M^2+S ≤ (m:ℝ)*u/8)
    (hx : 0 < x) (hx' : L ≤ 2*log x) (hx'' : log x ≤ L)
    (h : Front m u x) (hg : ¬ Dangerous M T x) :
    Success E S x := by
  let R := rate*log x +30+100000*√(M*L)-(m:ℝ)*u/8
  have hR : R + A*M^2 + S ≤ rate*log x := by
    unfold R
    linarith only [had]
  have hR' : R ≤ (T:ℝ) := by
    linarith only [hR,hT,hs,mul_nonneg (zero_le_one.trans ha) (sq_nonneg M),
      mul_le_mul_of_nonneg_left hx'' rate_pos.le,mul_le_mul_of_nonneg_right rate_le hl]
  have hh : ∃ y, Travel x u M R y := by
    obtain ⟨i,j,z,f,p,hf,hz,hc⟩ := h.start hx (by linarith only [hx',hb']) hb
    have hz' : z ≤ x := by
      exact_mod_cast (log_le_log_iff (Nat.cast_pos.mpr (p.path.pos hx))
        (Nat.cast_pos.mpr hx)).mp hz
    refine ⟨z,i,j,f,p,hf,hz',?_⟩
    have h₁ := sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hz.trans hx'')
      (zero_le_one.trans hm))
    unfold slack R
    linarith only [hc,h₁]
  obtain ⟨y,⟨a,b,f,p,hf,_,hc⟩,hy⟩ := arrive hm ht hx (by linarith only [hl,hT,hx'']) hR' hh hg
  obtain ⟨i,j,g,q,hq⟩ := fin M hm y (p.path.pos hx) hy
  refine ⟨_,_,_,p.path.append q,?_,?_⟩
  · push_cast
    linarith only [he,hq,Nat.cast_le (α:=ℝ) |>.mpr hf,Nat.cast_le (α:=ℝ) |>.mpr q.exceptions,
      Nat.cast_nonneg (α:=ℝ) j]
  push_cast
  unfold slack at hc
  linarith only [hc,hq,hR,mul_nonneg rate_pos.le (log_nat_nonneg y),sqrt_nonneg (M*log y)]

end Bounds.Variable
