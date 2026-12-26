import Bounds.PrefixWindow
import Bounds.PrefixRecord
import Bounds.PrefixUpper

/-! A lower deviation estimate uniform in the tail chosen after
the constrained part of the path. -/
noncomputable section
namespace Bounds.Prefix
open Real Density Trade Progression Filter

def tailBits (r : ℝ) := log 2 + fraction r*log 3

def rate (r : ℝ) := 1+fraction r+speed*tailBits r

def fast (d E : ℕ) (C : ℝ) (M y : ℕ) : Prop :=
  ∃ a z e, Trace (d + 2^M*y) a M z e ∧ e ≤ E ∧
    (a:ℝ)+M+tau z ≤ C*M

variable {M y d E R : ℕ} {r D t p C : ℝ}

lemma Growth.tailBits_pos (g : Growth d E r) : 0 < tailBits r := by
  have hr := g.rpos
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  unfold tailBits fraction
  positivity

lemma Growth.height (g : Growth d E r) (hy : 2^M ≤ 2*y) :
    tailBits r*M - log d - log 2 ≤ log (input 0 M d y) + log (barrier d M r) := by
  have h₁ : (2:ℝ)^M*2^M ≤ 2*input 0 M d y := by
    have h := Nat.mul_le_mul_left (2^M) hy
    rw [mul_left_comm] at h
    exact_mod_cast (show 2^M*2^M ≤ 2*input 0 M d y by simp [input]; omega)
  have hd := g.pos
  have hx : 0 < input 0 M d y := by unfold input; positivity
  have h₂ := log_le_log (by positivity) h₁
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by norm_num) (by positivity)] at h₂
  rw [barrier,log_exp,tailBits]
  linarith only [h₂]

private lemma parameters (g : Growth d E r) (hc : C < rate r) :
    ∃ D t p, Setting D 0 t p ∧ Price.Tail t p ∧ C < 1+fraction r+D*tailBits r := by
  have hp := g.tailBits_pos
  have h : (C-1-fraction r)/tailBits r < Price.speed 0 + 0*extra := by
    rw [Price.speed_free,zero_mul,add_zero,div_lt_iff₀ hp]
    unfold rate at hc
    linarith only [hc]
  obtain ⟨D,t,p,s,tail,hD⟩ := setting_exists le_rfl h
  rw [zero_mul,add_zero,div_lt_iff₀ hp] at hD
  exact ⟨D,t,p,s,tail,by linarith only [hD]⟩

private lemma margin (g : Growth d E r) (s : Setting D 0 t p)
    (hc : C < 1+fraction r+D*tailBits r) :
    ∃ R : ℕ, 20 ≤ R ∧ ∀ᶠ M : ℕ in atTop, 0 < window R M ∧
      D*log 2 ≤ (1+p-D*drift p)*window R M ∧
      ∀ y, 2^M ≤ 2*y → 2 ≤ barrier d M r * input 0 M d y ∧
        C*M < (1+fraction r)*M - log d/r + D*(log (input 0 M d y) + log (barrier d M r)
          - (window R M+3:ℝ)*log 2) := by
  let η := (1+fraction r+D*tailBits r-C)/2
  have he : 0 < η := half_pos (sub_pos.mpr hc)
  obtain ⟨R,hR,h⟩ := s.horizon he
  have hu := window_grow (by omega : 0<R)
  have h₁ := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop g.tailBits_pos
  have h₂ := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop he
  have ht : 0 < 1+p-D*drift p := by unfold drift; linarith only [s.step]
  refine ⟨R,hR,?_⟩
  filter_upwards [h,((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hu).eventually
    ((tendsto_id.const_mul_atTop ht).eventually (eventually_ge_atTop (D*log 2))),hu.eventually (eventually_gt_atTop 0),
    h₁.eventually (eventually_ge_atTop (log d + 2*log 2)),
    h₂.eventually (eventually_gt_atTop (log d/r + D*(log d+log 2)))] with M hM h₆ hm h₃ h₄
  obtain ⟨_,_,h₅⟩ := hM
  refine ⟨hm,h₆,?_⟩
  intro y hy
  have hz := g.height hy
  constructor
  · have hd := g.pos
    have h₇ : 0 < input 0 M d y := by unfold input; positivity
    rw [← log_le_log_iff (by norm_num) (mul_pos (show 0 < barrier d M r from exp_pos _) (by positivity)),
      log_mul (by exact (exp_pos _).ne') (by positivity)]
    change _ ≤ tailBits r*M at h₃
    linarith only [hz,h₃]
  have h₇ : (window R M:ℝ) ≤ ↑(M/R:ℕ) := by exact_mod_cast Nat.sqrt_le_self _
  change _ < η*M at h₄
  dsimp [η] at h₅ h₄
  have h₈ : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left hz s.rate.le,h₄,h₅,
    mul_le_mul_of_nonneg_left h₇ s.rate.le,
    mul_le_mul_of_nonneg_left h₈ (show 0 ≤ D*(window R M+3:ℝ) by have := s.rate; positivity)]

theorem lower (g : Growth d E r) (hc : C < rate r) :
    ∃ R : ℕ, 20 ≤ R ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
      mass (2^M) (fun y => 2^M ≤ 2*y ∧ fast d E C M y) ≤
      (2:ℝ)^M * exp (-c*window R M) := by
  obtain ⟨D,t,p,s,h,hD⟩ := parameters g hc
  obtain ⟨R,hR,h₁⟩ := margin g s hD
  obtain ⟨K,hK⟩ := exists_nat_gt C
  obtain ⟨c,hc',h₂⟩ := tail (h.cuts s.price s.gain) (fun _ _ => cut_mod s.price) K hR
  refine ⟨R,hR,c,hc',?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop d] with M hm hh hd
  have h₃ : d ≤ 2^M * 3^0 := by simpa using hd.trans (Nat.lt_two_pow_self.le : M ≤ 2^M)
  apply le_trans _ (hh.2 0 M d (by omega) h₃)
  apply mass_mono le_rfl
  rintro y _ ⟨hy,a,z,e,q,he,hf⟩
  by_contra hn
  have hx := g.pos
  obtain ⟨i,j,w,hw⟩ := steps_runs (tau_attained (q.pos (by positivity)))
  obtain ⟨f,w⟩ := trace_of_runs w
  obtain ⟨hb,hc⟩ := hm.2.2 y hy
  rw [← hw,Nat.cast_add] at hf
  have hT : a+M+i+j ≤ K*M := by
    exact_mod_cast (show (a:ℝ)+M+i+j ≤ K*M by
      linarith only [hf,mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg M)])
  have q' : Trace (input 0 M d y) a M z e := by simpa [input] using q
  have h₄ := force g q' he hb w s hm.1 hm.2.1 hn hT
  linarith only [h₄,hf,hc]

end Bounds.Prefix
