import Bounds.HorizonWord

/-! The converse. Every growth trajectory is within a uniform
distance of a nondecreasing function of slope at most log 2. -/
noncomputable section
namespace Bounds.Steer
open Density Real

variable {i : ℕ} {w : ℕ → ℕ} {S : ℝ}

lemma Word.agree (h : Word i w) {m n : ℕ} (hm : m ≤ n) :
    w n ≡ w m [MOD 2^(i+m)] := by
  induction n,hm using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ n hn ih =>
    exact ((h n).2.of_dvd (pow_dvd_pow _ (by omega))).trans ih

lemma growth (h : Word i w) (hg : Horizon.Guard S) {m n : ℕ} (hm : m ≤ n) :
    cost i w m ≤ cost i w n ∧
    cost i w n ≤ cost i w m + (n-m:ℝ)*log 2 + log S := by
  obtain ⟨y,p⟩ := best_run (i+m) (w n)
  have hu := hg p (Nat.add_le_add_left hm i)
  have hl := best_mono (Nat.add_le_add_left hm i) (w n)
  rw [best_modEq (h.agree hm)] at hu hl
  have hp := log_pos (by norm_num : (1:ℝ) < 3)
  constructor
  · have hw := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hl) hp.le
    unfold cost
    linarith
  unfold slope at hu
  have hs : 0<S := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hu) (by positivity)
  have hw := log_le_log (by positivity) hu
  rw [log_mul hs.ne' (by positivity),log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow] at hw
  push_cast at hw
  unfold cost
  linarith

def smooth (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0
  | k+1 => min (g (k+1)) (smooth g k + log 2)

lemma select (g : ℕ → ℝ) (n : ℕ) :
    ∃ m ≤ n, smooth g n = g m + (n-m:ℝ)*log 2 := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [smooth]⟩
  | succ n ih =>
    rw [smooth]
    rcases le_total (g (n+1)) (smooth g n + log 2) with h|h
    · exact ⟨n+1,le_rfl,by rw [min_eq_left h];simp⟩
    obtain ⟨m,hm,he⟩ := ih
    refine ⟨m,by omega,?_⟩
    rw [min_eq_right h,he]
    push_cast
    ring

lemma dominated (g : ℕ → ℝ) (n : ℕ) : smooth g n ≤ g n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_left ..

theorem envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i w, Word i w →
    ∃ f, f 0=0 ∧ Profile f ∧ ∀ k, f k ≤ cost i w k ∧ cost i w k ≤ f k+C := by
  obtain ⟨S,hs,hg⟩ := Horizon.bound
  refine ⟨log S,log_nonneg hs,?_⟩
  intro i w hw
  let g := cost i w
  refine ⟨smooth g,by simp [smooth,g,cost],?_,?_⟩
  · intro j
    rw [smooth]
    exact ⟨le_min ((dominated g j).trans (growth hw hg (Nat.le_succ j)).1)
      (le_add_of_nonneg_right (log_pos (by norm_num : (1:ℝ)<2)).le),min_le_right ..⟩
  intro k
  obtain ⟨m,hm,he⟩ := select g k
  refine ⟨dominated g k,?_⟩
  rw [he]
  exact (growth hw hg hm).2

#print axioms envelope
end Bounds.Steer
