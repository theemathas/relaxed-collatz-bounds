import Bounds.DensityPolicy

/-! A first-crossing decomposition and deterministic lower transfer.
The upper estimate only required the path selected by one strategy.
Here we must control every path simultaneously. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset

/-- Cut at the first crossing of a slope threshold u < 1. The
inequalities ensure that overshoot costs at most one halving. -/
theorem Trace.first {x a b y e : ℕ} (p : Trace x a b y e) {u : ℝ}
    (hu : u < 1) (h : slope a b ≤ u) :
    ∃ i j z f m n g, Mark x i j z f ∧ Trace z m n y g ∧
      a = i+m ∧ b = j+n ∧ e = f+g ∧ u < 2*slope i j ∧ slope i j ≤ u := by
  induction p generalizing u with
  | nil => simp only [slope_zero] at h; linarith
  | @up x a b y e p ih =>
    rw [slope_up] at h
    obtain ⟨i,j,z,f,m,n,g,w,q,ha,hb,he,hl,hs⟩ :=
      ih (u := u/3) (by linarith) (by linarith)
    have hc : slope (i+1) j ≤ u := by rw [slope_up]; linarith
    refine ⟨_,_,_,_,_,_,_,w.up (hc.trans hu.le),q,by omega,hb,by omega,?_,hc⟩
    rw [slope_up]
    linarith
  | @down x a b y e p ih =>
    rw [slope_down] at h
    by_cases hs : 1/2 ≤ u
    · refine ⟨_,_,_,_,_,_,_,(Mark.nil x).down,p,by omega,by omega,by omega,?_,?_⟩ <;>
        rw [slope_down,slope_zero] <;> linarith
    obtain ⟨i,j,z,f,m,n,g,w,q,ha,hb,he,hl,hr⟩ :=
      ih (u := 2*u) (by linarith) (by linarith)
    refine ⟨_,_,_,_,_,_,_,w.down,q,ha,by omega,he,?_,?_⟩ <;>
      rw [slope_down] <;> linarith

/-- A local test using at most h halvings, with an optional
exception restriction. -/
def Cheap (limited : Bool) (p ω : ℝ) (h x : ℕ) : Prop :=
  ∃ a b z e, Trace x a b z e ∧ (a:ℝ) ≤ p*b ∧ b ≤ h ∧
    drift p*h ≤ b*log 2 ∧ (limited → (e:ℝ) ≤ ω*h)

def Fast (limited : Bool) (C η : ℝ) (x : ℕ) : Prop :=
  ∃ a b e, Trace x a b 1 e ∧ (limited → (e:ℝ) ≤ η*log x) ∧
    (a:ℝ)+b < C*log x

theorem crossing_log {i j h : ℕ} {p : ℝ}
    (hl : exp (-(drift p*h)) < 2*slope i j)
    (hu : slope i j ≤ exp (-(drift p*h))) :
    drift p*h ≤ -log (slope i j) ∧ -log (slope i j) ≤ drift p*h+log 2 := by
  have h1 := log_lt_log (exp_pos _) hl
  have h2 := log_le_log (slope_pos _ _) hu
  rw [log_exp,log_mul (by norm_num) (slope_pos _ _).ne'] at h1
  rw [log_exp] at h2
  constructor <;> linarith

theorem short_crossing {limited : Bool} {p ω : ℝ} {x a b y e h : ℕ}
    (q : Trace x a b y e) (he : limited → (e:ℝ) ≤ ω*h)
    (hp : 0 < drift p) (hu : drift p*h ≤ -log (slope a b))
    (hb : b ≤ h) : Cheap limited p ω h x := by
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  have hd := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) hp.le
  rw [slope_log] at hu
  refine ⟨a,b,y,e,q,?_,hb,?_,he⟩
  · apply le_of_mul_le_mul_right _ h3
    unfold drift at hu hd
    linarith
  linarith only [hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) h3.le]

theorem long_crossing {C p : ℝ} {a b h : ℕ}
    (hc : 0 ≤ C) (ht : C*log 2 ≤ (1+p-C*drift p)*h)
    (hl : -log (slope a b) ≤ drift p*h+log 2)
    (hb : h < b) : C*(-log (slope a b)) ≤ (a:ℝ)+b := by
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  have h' : (h:ℝ)+1 ≤ b := by exact_mod_cast hb
  have ha : p*h ≤ a := by
    apply le_of_mul_le_mul_right _ h3
    unfold drift at hl
    rw [slope_log] at hl
    linarith only [hl,mul_le_mul_of_nonneg_right h' h2.le]
  linarith only [ha,h',ht,mul_le_mul_of_nonneg_left hl hc]

theorem slope_remaining {y i j f h : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (q : Trace y i j 1 f) (hy : 2*2^h ≤ y) :
    slope i j ≤ exp (-(drift p*h)) := by
  have he : slope i j * 2^h ≤ 1 := by
    have h2 : (2:ℝ)^h ≤ y := by exact_mod_cast show 2^h ≤ y by omega
    simpa using (mul_le_mul_of_nonneg_left h2 (slope_pos i j).le).trans q.lower
  have hl := log_nonpos (mul_nonneg (slope_pos _ _).le (by positivity)) he
  rw [log_mul (slope_pos _ _).ne' (by positivity),log_pow] at hl
  apply (log_le_iff_le_exp (slope_pos _ _)).mp
  unfold drift
  linarith only [hl,mul_nonneg (mul_nonneg hp (log_nonneg (by norm_num : (1:ℝ)≤3)))
    (Nat.cast_nonneg (α:=ℝ) h)]

theorem lower_remaining {limited : Bool} {C p ω : ℝ} {x a b y e i j f h T : ℕ}
    (hc : 0 ≤ C) (hp : 0 ≤ p) (hd : 0 < drift p)
    (hh : 0 < h) (ht : C*log 2 ≤ (1+p-C*drift p)*h)
    (hx : 0 < x) (good : ¬ Hit (Cheap limited p ω h) T (2^h) x)
    (m : Mark x a b y e) (q : Trace y i j 1 f)
    (he : limited → (f:ℝ) ≤ ω*h) (hT : a+b+i+j ≤ T) :
    C*(log x + log (slope a b) - (h+1:ℝ)*log 2) ≤ (i:ℝ)+j := by
  by_cases hy : 2*2^h ≤ y
  · have hu : exp (-(drift p*h)) < 1 := exp_lt_one_iff.mpr (by
      have h' := mul_pos hd (Nat.cast_pos (α:=ℝ) |>.mpr hh)
      linarith)
    obtain ⟨a',b',z,e',u,v,g,w,t,hi,hj,hf,hl,hr⟩ :=
      q.first hu (slope_remaining hp q hy)
    obtain ⟨hg,hg'⟩ := crossing_log hl hr
    have hb : h < b' := by
      by_contra! hn
      have he' : limited → (e':ℝ) ≤ ω*h := fun r =>
        (Nat.cast_le.mpr (show e' ≤ f by omega)).trans (he r)
      exact good ⟨a,b,y,e,m,by omega,hy,short_crossing w.path he' hd hg hn⟩
    have hv := long_crossing hc ht hg' hb
    have hg'' : limited → (g:ℝ) ≤ ω*h := fun r =>
      (Nat.cast_le.mpr (show g ≤ f by omega)).trans (he r)
    have rest := lower_remaining hc hp hd hh ht hx good (m.append w) t hg'' (by omega)
    rw [slope_add,log_mul (slope_pos _ _).ne' (slope_pos _ _).ne'] at rest
    rw [hi,hj]
    push_cast
    linarith only [rest,hv]
  have hy' : (y:ℝ) ≤ 2*2^h := by exact_mod_cast le_of_not_ge hy
  have hl := log_le_log (mul_pos (slope_pos a b) (Nat.cast_pos.mpr hx))
    (m.path.lower.trans hy')
  rw [log_mul (slope_pos _ _).ne' (by positivity),log_mul (by norm_num) (by positivity),log_pow]
    at hl
  exact (mul_nonpos_of_nonneg_of_nonpos hc (by linarith only [hl])).trans (by positivity)
termination_by i+j
decreasing_by omega

theorem lower_no_hit {limited : Bool} {C p ω : ℝ} {x a b f h T : ℕ}
    (hc : 0 ≤ C) (hp : 0 ≤ p) (hd : 0 < drift p)
    (hh : 0 < h) (ht : C*log 2 ≤ (1+p-C*drift p)*h)
    (hx : 0 < x) (good : ¬ Hit (Cheap limited p ω h) T (2^h) x)
    (q : Trace x a b 1 f)
    (he : limited → (f:ℝ) ≤ ω*h) (hT : a+b ≤ T) :
    C*(log x - (h+1:ℝ)*log 2) ≤ (a:ℝ)+b := by
  simpa using lower_remaining hc hp hd hh ht hx good (.nil x) q he (by omega)

end Bounds.Density
