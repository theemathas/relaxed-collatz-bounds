import Bounds.PrefixGrowth
import Bounds.PrefixTest
import Bounds.ProgressionProfile

/-! A record after a constrained prefix. The prefix need not end at a
record and the continuation has no exception constraint. -/
noncomputable section
namespace Bounds.Prefix
open Real Density Trade Progression

variable {d x y a b z e i j f M E u v w T h : ℕ} {s D t p r : ℝ}

private lemma attach (q : Trace x a b y e) (m : Mark y i j z f)
    (guard : ∀ {a' b' y' e'}, Trace x a' b' y' e' → b' ≤ b → e' ≤ e →
      slope (a+i) (b+j) ≤ slope a' b') :
    Mark x (a+i) (b+j) z (e+f) := by
  induction q with
  | nil => simpa using m
  | @up x a b y e q ih =>
    have h := guard (Trace.nil x) (Nat.zero_le _) (Nat.zero_le _)
    rw [slope_zero] at h
    have p₁ : Mark (3*x+1) (a+i) (b+j) z (e+f) := by
      apply ih m
      intro a' b' y' e' q' hb he
      have g := guard (.up q') hb (Nat.add_le_add_right he _)
      rw [Nat.succ_add,slope_up,slope_up] at g
      linarith only [g]
    rw [Nat.succ_add,Nat.add_right_comm e]
    rw [Nat.succ_add] at h
    exact p₁.up h
  | @down x a b y e q ih =>
    rw [Nat.succ_add]
    apply Mark.down
    apply ih m
    intro a' b' y' e' q' hb he
    have g := guard (.down q') (Nat.succ_le_succ hb) he
    rw [Nat.succ_add,slope_down,slope_down] at g
    linarith only [g]

lemma cross_any (hs : 0 < s) (q : Trace x a M y e)
    (guard : ∀ {a' b' y' e'}, Trace x a' b' y' e' → b' ≤ M → e' ≤ e →
      s ≤ slope a' b') (hy : 0 < x) (hbar : 2 ≤ s * x)
    (w : Trace y i j 1 f) :
    ∃ u v z g₁ k l g₂, Mark x (a+u) (M+v) z (e+g₁) ∧
      Trace z k l 1 g₂ ∧ i=u+k ∧ j=v+l ∧ s < 4*slope (a+u) (M+v) := by
  have ha := slope_pos a M
  have hh := guard q le_rfl le_rfl
  have hw := (q.append w).lower
  rw [Nat.cast_one,slope_add] at hw
  have h₁ : slope i j ≤ (s/2)/slope a M := by
    rw [le_div_iff₀ ha]
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<x by positivity)
    change 2 ≤ s*x at hbar
    linarith only [hw,hbar]
  have h₂ : s/2/slope a M < 1 := (div_lt_one ha).mpr (by
    change s ≤ _ at hh
    linarith only [hh,hs])
  obtain ⟨k,l,z,g₁,m,n,g₂,m₁,t₁,hk,hl,_,hlo,hhi⟩ := w.first h₂ h₁
  rw [div_lt_iff₀ ha] at hlo
  rw [le_div_iff₀ ha] at hhi
  refine ⟨k,l,z,g₁,m,n,g₂,attach q m₁ ?_,t₁,hk,hl,?_⟩
  · intro a' b' y' e' q' hb he'
    rw [slope_add]
    have h₃ := guard q' hb he'
    change s ≤ _ at h₃
    linarith only [hhi,h₃,hs]
  · rw [slope_add]
    linarith only [hlo]

theorem force_any {G : ℕ} {S : ℝ} (hs : 0 < S)
    (q : Trace (input G M d y) a M z e)
    (guard : ∀ {a' b' y' e'}, Trace (input G M d y) a' b' y' e' → b' ≤ M → e' ≤ e →
      S ≤ slope a' b')
    (hx : 0 < input G M d y)
    (hbar : 2 ≤ S * input G M d y)
    (w : Trace z i j 1 f) (s : Setting D 0 t p) (hh : 0 < h)
    (htime : D*log 2 ≤ (1+p-D*drift p)*h)
    (good : ¬ Bad (Price.Cut t p h) G M d h T y) (hT : a+M+i+j ≤ T) :
    (a:ℝ)+M +
    D*(log (input G M d y) + log (S) - (h+3:ℝ)*log 2)
    ≤ (a:ℝ)+M+i+j := by
  obtain ⟨u,v,z',g₁,k,l,g₂,m,q',hu,hv,hh'⟩ := cross_any hs q guard hx hbar w
  have hg : ¬ Hit (Price.Cut t p h) (k+l) (2^h) z' := by
    rintro ⟨u',v',w',g',m',hk,h₁,h₂⟩
    exact good ⟨_,_,_,_,m.append m',by omega,by omega,h₁,h₂⟩
  have h₂ : D*(log z' - (h+1:ℝ)*log 2) ≤ (k:ℝ)+l := by
    simpa using Price.lower_remaining s.charge s.price s.rate le_rfl s.rel
      s.step.le s.up s.gain hh htime (m.path.pos hx) hg (.nil z') q' (by omega)
  have h₃ := log_le_log (mul_pos (slope_pos _ _) (Nat.cast_pos (α:=ℝ) |>.mpr hx)) m.path.lower
  rw [log_mul (slope_pos _ _).ne' (by positivity)] at h₃
  have h₄ := log_le_log hs hh'.le
  rw [log_mul (by norm_num) (slope_pos _ _).ne',show (4:ℝ)=2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at h₄
  rw [hu,hv]
  push_cast
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ s.rate.le,
    mul_le_mul_of_nonneg_left h₄ s.rate.le,
    Nat.cast_nonneg (α:=ℝ) u,Nat.cast_nonneg (α:=ℝ) v]

theorem force (g : Growth d E r) (q : Trace (input 0 M d y) a M z e) (he : e ≤ E)
    (hbar : 2 ≤ barrier d M r * input 0 M d y)
    (w : Trace z i j 1 f) (s : Setting D 0 t p) (hh : 0 < h)
    (htime : D*log 2 ≤ (1+p-D*drift p)*h)
    (good : ¬ Bad (Price.Cut t p h) 0 M d h T y) (hT : a+M+i+j ≤ T) :
    (1+fraction r)*M - log d/r +
    D*(log (input 0 M d y) + log (barrier d M r) - (h+3:ℝ)*log 2)
    ≤ (a:ℝ)+M+i+j := by
  let x := input 0 M d y
  have hd := g.pos
  have hx : 0 < x := by unfold x input; positivity
  have hmod : x ≡ d [MOD 2^M] := by simp [x,input,Nat.ModEq]
  have h₁ := force_any (S:=barrier d M r) (exp_pos _) q
    (fun q' hb he' => g.guard q' hmod hb (he'.trans he)) hx hbar w s hh htime good hT
  linarith only [h₁,g.prefix q hmod le_rfl he]

end Bounds.Prefix
