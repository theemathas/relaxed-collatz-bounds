import Bounds.SpeedCountCode
import Bounds.DensityExponential

/-! Multiplication of conditional estimates for tests reading ordered
dyadic digit windows. Earlier tests can depend on every lower bit. -/

noncomputable section
namespace Bounds.Speed
open Finset Bounds.Density
open scoped Classical

variable {a b w B d : ℕ} {ε : ℝ} {Q F : ℕ → Prop}

private def indicator (F : ℕ → Prop) (x : ℕ) : ℝ := if F x then 1 else 0

private lemma avg_indicator (b : ℕ) (F : ℕ → Prop) :
    avg b (indicator F) = mass (2^b) F / (2:ℝ)^b := by
  rw [avg, mass_eq]
  rfl

private lemma mod_lift (ha : a ≤ b)
    (h : ∀ x, Q (x % 2^a) ↔ Q x) (x : ℕ) : Q (x % 2^b) ↔ Q x := by
  exact (h _).symm.trans (by rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 ha), h x])

private lemma avg_indicator_large (hb : b ≤ B) (hf : ∀ x, F (x % 2^b) ↔ F x) :
    avg B (indicator F) = avg b (indicator F) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hb
  apply avg_large
  intro x
  simp [indicator, hf]

/-- The first event depends on `a` bits. The second has a uniform
bound for each prefix of this length. -/
theorem conditional_step (hb : a + w ≤ B)
    (hq : ∀ x, Q (x % 2^a) ↔ Q x) (hf : ∀ x, F (x % 2^(a+w)) ↔ F x)
    (h : ∀ x, mass (2^w) (fun y => F (x + 2^a*y)) ≤ (2:ℝ)^w * ε) :
    mass (2^B) (fun x => Q x ∧ F x) ≤ mass (2^B) Q * ε := by
  have hs : ∀ x, (Q (x % 2^(a+w)) ∧ F (x % 2^(a+w))) ↔ (Q x ∧ F x) :=
    fun x => and_congr (mod_lift (Nat.le_add_right _ _) hq x) (hf x)
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^B)).mp
  rw [mul_div_right_comm, ← avg_indicator, ← avg_indicator, avg_indicator_large hb hs,
    avg_indicator_large (show a ≤ B by omega) hq, avg_split, ← avg_mul']
  apply avg_mono
  intro i
  have hq' (j : ℕ) : Q (i + 2^a*j) ↔ Q i := by
    rw [← hq (i + 2^a*j), Nat.add_mul_mod_self_left, hq]
  by_cases hi : Q i
  · have he : (fun y => indicator (fun x => Q x ∧ F x) (i+2^a*y)) =
        indicator (fun y => F (i+2^a*y)) := by
      funext y
      simp [indicator, hq', hi]
    rw [he, avg_indicator, show indicator Q i = 1 from if_pos hi, one_mul]
    exact (div_le_iff₀ (by positivity)).mpr ((h i).trans (mul_comm _ _).le)
  · simp [indicator, hq', hi, avg_const]

/-- Joint success on any spaced index set for a fixed monotone path. -/
theorem spaced_mass {P : ℕ → ℕ → ℕ → Prop} {lo : ℕ → ℕ → ℕ}
    (hε : 0 ≤ ε) (hs : ∀ i j u v, i+d ≤ j → u ≤ v → lo i u + w ≤ lo j v)
    (hp : ∀ i u x, P i u (x % 2^(lo i u+w)) ↔ P i u x)
    (hh : ∀ i u x, mass (2^w) (fun y => P i u (x+2^(lo i u)*y)) ≤ (2:ℝ)^w * ε)
    {f : ℕ → ℕ} (hf : Monotone f) {s : Finset ℕ} (hd : Spaced d s)
    (hb : ∀ i ∈ s, lo i (f i) + w ≤ B) :
    mass (2^B) (fun x => ∀ i ∈ s, P i (f i) x) ≤ (2:ℝ)^B * ε^s.card := by
  induction s using Finset.induction_on_max with
  | h0 => simpa using mass_le (2^B) (fun _ => True)
  | step j s hj ih =>
    let Q x := ∀ i ∈ s, P i (f i) x
    have hq (x : ℕ) : Q (x % 2^(lo j (f j))) ↔ Q x := by
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      have hij := hd i (mem_insert_of_mem hi) j (mem_insert_self _ _) (hj i hi)
      exact mod_lift (hs i j _ _ hij (hf (hj i hi).le)) (hp i (f i)) x
    have hcond := conditional_step (hb j (mem_insert_self _ _)) hq (hp j (f j)) (hh j (f j))
    have hd' : Spaced d s := fun i hi k hk => hd i (mem_insert_of_mem hi) k (mem_insert_of_mem hk)
    have hm : mass (2^B) Q ≤ (2:ℝ)^B * ε^s.card :=
      ih hd' (fun i hi => hb i (mem_insert_of_mem hi))
    have he : (fun x => ∀ i ∈ insert j s, P i (f i) x) = (fun x => Q x ∧ P j (f j) x) := by
      funext x
      simp [Q, and_comm]
    have hj' : j ∉ s := fun h => (hj j h).false
    rw [he, card_insert_of_notMem hj', pow_succ, ← mul_assoc]
    exact hcond.trans (mul_le_mul_of_nonneg_right hm hε)

end Bounds.Speed
