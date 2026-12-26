import Bounds.OrdinaryTest
import Bounds.CouplingBasic

/-! An ordinary visit above the scale where the union over record
locations costs too much. The threshold may vary with the input size. -/
noncomputable section
namespace Bounds.Wide
open Density Real Prefix Progression Filter

variable {M A K d J T h x z : ℕ} {C δ : ℝ}

def miss (C : ℝ) (z x : ℕ) : Prop :=
  ¬ ∃ t : ℕ, (t:ℝ) ≤ C*log x ∧ ordinary^[t] x ≤ 2^z

lemma detect (hc : 0 < C) (hp : 1+(1+δ)/2 ≤ C*drift ((1+δ)/2))
    (hh : C*log 2 ≤ h) (ht : ⌊C*log x⌋₊ ≤ T)
    (hd : T ≤ 2^h) (hz : h < z) (hn : miss C z x) :
    Hit (High h δ) T (2^h) x := by
  have hx : 0 < x := by
    by_contra! he
    have : x=0 := by omega
    exact hn ⟨0,by simp [this],by simp [this]⟩
  by_contra good
  classical
  have hex : ∃ y, Journey true C x y := ⟨x,.nil hx⟩
  set y := Nat.find hex
  obtain ⟨a,b,e,p,he,h₁,h₂⟩ := Nat.find_spec hex
  have cost := journey_cost hc.le h₁ h₂
  have hab : a+b ≤ T := by
    apply le_trans _ ht
    apply Nat.le_floor
    simpa using cost
  have hsmall : y < 2*2^h := by
    by_contra! hy
    have g : ¬ High h δ y := fun hb => good ⟨a,b,y,e,p,hab,hy,hb⟩
    obtain ⟨v,hv,q⟩ := journey_extend p he h₂ (by omega) hy (ordinary_block hc hp hh y g)
    exact hv.not_ge (Nat.find_min' hex q)
  rw [← pow_succ'] at hsmall
  exact hn ⟨a+b,by simpa using cost,by
    rw [Prefix.iterate p.path (he rfl)]
    exact hsmall.le.trans (Nat.pow_le_pow_right (by decide) hz)⟩

lemma height (hd : d ≤ 3^A) (hy : x < 2^M) :
    log (3^A*x+d : ℕ) ≤ log (3^A*2^M : ℕ) := by
  rcases (3^A*x+d).eq_zero_or_pos with he|hp
  · rw [he,Nat.cast_zero,log_zero]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ 3^A*2^M from Nat.succ_le_of_lt (by positivity)))
  apply log_le_log (by positivity)
  rw [Nat.cast_le]
  exact (Nat.add_le_add_left hd _).trans (by
    rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ hy)

lemma clock (K : ℕ) (hc : 0 < C) :
    ∃ J : ℕ, ∀ M A d x : ℕ, A ≤ K*M → d ≤ 3^A → x < 2^M →
    ⌊C*log (3^A*x+d : ℕ)⌋₊ ≤ J*M := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (C*(K*log 3+log 2))
  refine ⟨J,?_⟩
  intro M A d x hA hd hx
  apply Nat.floor_le_of_le
  have h₁ := height hd hx
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    log_mul (by positivity) (by positivity),log_pow,log_pow] at h₁
  have h₂ : (A:ℝ) ≤ K*M := by exact_mod_cast hA
  have h₃ := mul_le_mul_of_nonneg_right h₂ (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,mul_le_mul_of_nonneg_left h₃ hc.le,
    mul_le_mul_of_nonneg_right hJ.le (Nat.cast_nonneg M)]

theorem finite (hc : 0 < C) (hp : 1+(1+δ)/2 ≤ C*drift ((1+δ)/2))
    (hd' : 0 < δ) (hh : C*log 2 ≤ h)
    (ht : ∀ x, x < 2^M → ⌊C*log (3^A*x+d : ℕ)⌋₊ ≤ T)
    (hz : h < z) {R : ℕ} (hs : Separate M R) (hr : T+h+A ≤ R) (hm : 100 ≤ M)
    (hu : h ≤ M/20) (hT : T ≤ 2^h)
    (he : 40*((T:ℝ)+1)^3 ≤ exp (δ^2/2/2*h)) (hd : d ≤ 3^A) :
    mass (2^M) (fun x => miss C z (3^A*x+d)) ≤ (2:ℝ)^M*exp (-(δ^2/2/2)*h) := by
  have hb : mass (2^h) (High h δ) ≤ ((2:ℝ)^h+2^h)*exp (-(δ^2/2)*h) := by
    simpa using mass_high h (2^h) hd'.le
  have hw : ∀ u, High h δ u → High h δ (u%2^h) := by
    intro u
    simp only [High,Coupling.ups_mod,imp_self]
  apply le_trans _ (Prefix.rare_at (B:=0) (d:=d) hs hm hr hu hw hT hb he
    (by simpa using hd))
  apply mass_mono le_rfl
  intro x hx hf
  obtain ⟨a,b,y,e,q,ht,hy,hg⟩ := detect hc hp hh (ht x hx) hT hz hf
  exact ⟨_,_,_,_,by simpa [input,add_comm] using q,by omega,ht,hy,hg⟩

end Bounds.Wide
