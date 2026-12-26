import Bounds.LiftLaw
import Bounds.EntropyResample

/-! Terminate resampling by ordinary drift on binary blocks. No
relaxed path estimate is used to get the ordinary tail. -/
noncomputable section
namespace Bounds.Resample
open Real Filter Finset Density
open scoped Classical

variable {C D δ : ℝ} {h N T n x z : ℕ}

theorem ordinary_short (hx : 0 < x) (hc : 0 < C)
    (hp : 1+(1+δ)/2 ≤ C*drift ((1+δ)/2))
    (hh : C*log 2 ≤ h) (ht : ⌊C*log x⌋₊ ≤ T) (hd : T ≤ 2^h)
    (good : ¬ Hit (High h δ) T (2^h) x) :
    ∃ a b y, Trace x a b y 0 ∧ (a:ℝ)+b ≤ C*log x ∧ y < 2^(h+1) := by
  have hex : ∃ y, Journey true C x y := ⟨x,.nil hx⟩
  set y := Nat.find hex
  obtain ⟨a,b,e,p,hp',h1,h2⟩ := Nat.find_spec hex
  have cost := journey_cost hc.le h1 h2
  have hab : a+b ≤ T := le_trans (Nat.le_floor (by simpa using cost)) ht
  refine ⟨a,b,y,(hp' rfl) ▸ p.path,cost,?_⟩
  rw [pow_succ']
  by_contra! hy
  have hn : ¬ High h δ y := fun hb => good ⟨a,b,y,e,p,hab,hy,hb⟩
  obtain ⟨z,hz,q⟩ := journey_extend p hp' h2 (by omega) hy (ordinary_block hc hp hh y hn)
  exact hz.not_ge (Nat.find_min' hex q)

theorem ordinary_clock {a b y : ℕ} (q : Trace (2*x+1) a b y 0)
    (hy : y < 2^(h+1)) (hh : 1 ≤ h) (hl : 2^(1000*h) ≤ N)
    (hx : N ≤ 2^h*x) : log N / 10 ≤ (a:ℝ)+b := by
  have hn : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le (by positivity) hl
  have h₁ : (2*x+1:ℝ) ≤ 2^b*y := by
    have hs := mul_le_mul_of_nonneg_left q.lower (show 0 ≤ (2:ℝ)^b by positivity)
    push_cast at hs
    have ht := mul_le_mul_of_nonneg_right (slope_floor a b)
      (show (0:ℝ) ≤ 2*x+1 by positivity)
    linarith only [hs,ht]
  have h₂ : (N:ℝ) ≤ 2^(h+b+(h+1)) := by
    rw [pow_add,pow_add,mul_assoc]
    refine le_trans (by exact_mod_cast hx : (N:ℝ) ≤ 2^h*x) ?_
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hy.le : (y:ℝ) ≤ 2^(h+1))
        (by positivity))) (by positivity)
    linarith only [h₁,Nat.cast_nonneg (α:=ℝ) x]
  have ha := log_le_log hn h₂
  have hb := log_le_log (by positivity : (0:ℝ)<2^(1000*h))
    (by exact_mod_cast hl : (2:ℝ)^(1000*h) ≤ N)
  rw [log_pow] at ha hb
  push_cast at ha hb
  have ht : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hk : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right ht (log_pos (by norm_num : (1:ℝ)<2)).le,
    mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) b),Nat.cast_nonneg (α:=ℝ) a,
    log_pos (by norm_num : (1:ℝ)<2)]

theorem mapped_count (N : ℕ) (P : ℕ → Prop) :
    mass N (fun x => P (2*x+1)) ≤ mass (2*N) P := by
  rw [mass,mass,Nat.cast_le]
  apply card_le_card_of_injOn (fun x => 2*x+1)
  · intro x hx
    simp only [mem_coe,mem_filter,mem_range] at hx ⊢
    exact ⟨by omega,hx.2⟩
  intro x _ y _ he
  dsimp at he
  omega

theorem small_count (N h : ℕ) (hl : 2^h ≤ N) :
    mass N (fun x => 2^h*x < N) ≤ 2*N/(2:ℝ)^h := by
  refine le_trans (le_trans ?_ (mass_small N (N/2^h+1))) ?_
  · refine mass_mono le_rfl fun x _ hx => ?_
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr (by
      rw [mul_comm]; exact hx.le))
  rw [le_div_iff₀ (by positivity)]
  have ha := Nat.mul_div_le N (2^h)
  exact_mod_cast (show (N/2^h+1)*2^h ≤ 2*N by linarith only [ha,hl])

end Bounds.Resample
