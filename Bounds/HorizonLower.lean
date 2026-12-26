import Bounds.HorizonForce
import Bounds.PrefixRare

/-! Uniform lower deviation for an arbitrary word. -/
noncomputable section
namespace Bounds.Horizon
open Real Density Trade Progression Prefix Filter

variable {B A M K R : ℕ} {D t p ε S : ℝ}

def coef (K : ℕ) := log 2 + K*log 3

lemma coef_pos (K : ℕ) : 0 < coef K := by
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  unfold coef
  positivity

lemma bits_limit (h : A ≤ K*M) :
    0 ≤ bits A M ∧ bits A M ≤ coef K*M := by
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  have hA : (A:ℝ) ≤ K*M := by exact_mod_cast h
  unfold bits coef
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right hA h₃.le]⟩

lemma budget (K : ℕ) :
    ∃ J : ℕ, ∀ M G B d, B+G ≤ K*M → target G B d M ≤ J*(M:ℝ) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*K+speed*coef K)
  refine ⟨J,?_⟩
  intro M G B d h
  have ha : best B d + G ≤ K*M := by have := best_bound B d; omega
  have h₁ : (best B d:ℝ) ≤ K*M := by exact_mod_cast (show best B d ≤ K*M by omega)
  have h₂ : (B:ℝ) ≤ K*M := by exact_mod_cast (show B ≤ K*M by omega)
  unfold target
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hJ.le (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_left (bits_limit ha).2 speed_pos.le]

lemma margin (s : Setting D 0 t p) (hε : 0 < ε)
    (hd : (speed-D)*coef K ≤ ε/2) (S : ℝ) :
    ∃ R : ℕ, 20 ≤ R ∧ ∀ᶠ M : ℕ in atTop, 0 < window R M ∧
      D*log 2 ≤ (1+p-D*drift p)*window R M ∧
      log S + 2*log 2 ≤ M*log 2 ∧
      ∀ A, A ≤ K*M → speed*bits A M ≤ ε*M +
        D*(bits A M - log S - (window R M+4:ℝ)*log 2) := by
  obtain ⟨R,hR,h⟩ := s.horizon (show 0 < ε/4 by positivity)
  have hu := window_grow (by omega : 0<R)
  have h₁ := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
    (log_pos (by norm_num : (1:ℝ)<2))
  have h₂ := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (show 0 < ε/4 by positivity)
  have ht : 0 < 1+p-D*drift p := by unfold drift; linarith only [s.step]
  refine ⟨R,hR,?_⟩
  filter_upwards [h,((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hu).eventually
    ((tendsto_id.const_mul_atTop ht).eventually (eventually_ge_atTop (D*log 2))),hu.eventually (eventually_gt_atTop 0),
    h₁.eventually (eventually_ge_atTop (log S + 2*log 2)),
    h₂.eventually (eventually_ge_atTop (D*(log S+1)))] with M hM h₆ hm h₃ h₄
  obtain ⟨_,_,h₅⟩ := hM
  refine ⟨hm,h₆,h₃,?_⟩
  intro A hA
  obtain ⟨hlo,hhi⟩ := bits_limit hA
  have h₀ : (speed-D)*bits A M ≤ ε/2*M := by
    rcases le_total D speed with hd'|hd'
    · exact (mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hd')).trans
        (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hd (by positivity))
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd') hlo).trans (by positivity)
  have h₇ : (window R M:ℝ) ≤ ↑(M/R:ℕ) := by exact_mod_cast Nat.sqrt_le_self _
  change D*(log S+1) ≤ ε/4*M at h₄
  have h₈ : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith only [h₀,h₄,h₅,mul_le_mul_of_nonneg_left h₇ s.rate.le,
    mul_le_mul_of_nonneg_left h₈ (show 0 ≤ D*(window R M+4:ℝ) by have := s.rate; positivity)]

theorem lower (K : ℕ) (he : 0 < ε) :
    ∃ R : ℕ, 20 ≤ R ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
      ∀ G B d, B+G ≤ K*M → d ≤ 2^B*3^G →
      mass (2^M) (fun y => 2^M ≤ 2*y ∧
        (tau (d+2^B*(3^G*y)):ℝ)+ε*M < target G B d M) ≤
        (2:ℝ)^M * exp (-c*window R M) := by
  have hc := coef_pos K
  have hl : speed-ε/2/coef K < Price.speed 0+0*extra := by
    rw [Price.speed_free,zero_mul,add_zero]
    exact sub_lt_self _ (by positivity)
  obtain ⟨D,t,p,s,h,hD⟩ := setting_exists le_rfl hl
  have hd : (speed-D)*coef K ≤ ε/2 := by
    rw [←le_div_iff₀ hc]
    linarith only [hD]
  obtain ⟨S,hS,hg⟩ := bound
  obtain ⟨R,hR,h₁⟩ := margin s he hd S
  obtain ⟨J,hJ⟩ := budget K
  obtain ⟨c,hc',h₂⟩ := tail (h.cuts s.price s.gain) (fun _ _ => cut_mod s.price) (J+K) hR
  refine ⟨R,hR,c,hc',?_⟩
  filter_upwards [h₁,h₂] with M hm hh
  intro G B d hB hd
  have hG : G ≤ (J+K)*M := by rw [add_mul]; omega
  apply le_trans _ (hh.2 G B d hG hd)
  apply mass_mono le_rfl
  rintro y _ ⟨hy,hf⟩
  by_contra hn
  rw [← show input G B d y = d+2^B*(3^G*y) by simp [input]] at hf
  have hT : tau (input G B d y) ≤ J*M := by
    exact_mod_cast (show (tau (input G B d y):ℝ) ≤ J*M by
      linarith only [hf,hJ M G B d hB,mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) M)])
  have h₃ := force hS hg hy hm.2.2.1 s hm.1 hm.2.1 hn (by rw [add_mul]; omega)
  unfold target at hf
  linarith only [hf,h₃,hm.2.2.2 _ (show best B d+G ≤ K*M by have := best_bound B d; omega)]

end Bounds.Horizon
