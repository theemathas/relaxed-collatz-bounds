import Bounds.HorizonWord
import Bounds.HorizonLaw

/-! Prescribe the progression law for the optimal time along
a whole nested family of residues simultaneously. -/
noncomputable section
namespace Bounds.Steer
open Real Density Filter Horizon

def prediction (G i x k : ℕ) (f : ℕ → ℝ) (M : ℕ) : ℝ :=
  target G i x M + k + (1/log 3+speed)*f k

lemma predict {i x G k M : ℕ} {w : ℕ → ℕ} (hx : w 0=x) (f : ℕ → ℝ) :
    target G (i+k) (w k) M - prediction G i x k f M =
      (1/log 3+speed)*(cost i w k - f k) := by
  have hp := log_pos (by norm_num : (1:ℝ)<3)
  unfold prediction target bits cost
  rw [hx]
  push_cast
  field_simp
  ring

theorem spectrum :
    ∃ C : ℝ, 0<C ∧ ∀ i x : ℕ, x < 2^i → ∀ f : ℕ → ℝ, f 0=0 → Profile f →
    ∃ w, w 0=x ∧ Word i w ∧ (∀ k, |cost i w k - f k| ≤ C) ∧
      ∀ K : ℕ, ∀ ε : ℝ, 0<ε → ∃ c : ℝ, 0<c ∧ ∀ᶠ M : ℕ in atTop,
        ∀ G k : ℕ, i+k+G ≤ K*M →
          mass (2^M) (fun y => 2^M ≤ 2*y ∧
            ε*M < |(tau (w k+2^(i+k)*(3^G*y)):ℝ)-prediction G i x k f M|) ≤
            (2:ℝ)^M * exp (-c*√M) := by
  obtain ⟨C,hC,h⟩ := infinite
  refine ⟨C,hC,?_⟩
  intro i x hx f hf hp
  obtain ⟨w,hx',hw,hb⟩ := h i x hx f hf hp
  refine ⟨w,hx',hw,hb,?_⟩
  intro K ε he
  obtain ⟨c,hc,hl⟩ := law K (half_pos he)
  let L := |1/log 3+speed| * C
  obtain ⟨N,hN⟩ := exists_nat_gt (L/(ε/2))
  rw [div_lt_iff₀' (half_pos he)] at hN
  refine ⟨c,hc,?_⟩
  filter_upwards [hl,eventually_ge_atTop N] with M hm hM
  intro G k hk
  have hz := (hw k).1.le.trans (Nat.le_mul_of_pos_right _ (by positivity : 0<3^G))
  apply le_trans _ (hm G (i+k) (w k) hk hz)
  apply mass_mono le_rfl
  intro y _ hy
  refine ⟨hy.1,?_⟩
  have ha : |target G (i+k) (w k) M - prediction G i x k f M| ≤ L := by
    rw [predict hx',abs_mul]
    exact mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)
  have hu := abs_sub_le ((tau (w k+2^(i+k)*(3^G*y)):ℝ))
    (target G (i+k) (w k) M) (prediction G i x k f M)
  have hh := hN.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM) (half_pos he).le)
  linarith only [hy.2,ha,hu,hh]

#print axioms spectrum
end Bounds.Steer
