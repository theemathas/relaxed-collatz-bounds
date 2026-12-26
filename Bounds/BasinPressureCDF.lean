import Bounds.BasinPressure
import Bounds.RejoinSum

/-!
# The one-sided large deviation envelope

Following a word of cost at most j on m low digits permits any fresh
optimal word on the remaining digits, after an odd affine permutation.
This gives a convolution lower bound, and exponential tilting gives
upper bounds. The finite approximation loss is uniform in the threshold.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Rejoin Finset Filter
open scoped Classical Topology

def logCDF (n j : ℕ) := log (low n j) - n*log 2

def envelope (p : ℝ) := ⨅ θ : Set.Ici (0:ℝ), pressure θ + θ.val*p

variable {θ K p : ℝ} {n j : ℕ}

private theorem low_one (n j : ℕ) : 1 ≤ low n j := by
  have h : best n 0 = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨_,q⟩ := best_run n 0
      exact Nat.eq_zero_of_le_zero ((best_le q.down).trans ih.le)
  apply le_trans _ (mass_mono (P:=fun _ => True) (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) _)
  · simp [mass]
  intro x hx _
  rw [show x=0 by omega,h]
  exact Nat.zero_le _

theorem low_pos (n j : ℕ) : 0 < low n j := zero_lt_one.trans_le (low_one n j)

theorem logCDF_eq (n j : ℕ) :
    logCDF n j = log (mass (2^n) (fun i => best n i ≤ j) / 2^n) := by
  change _ = log (low n j / 2^n)
  rw [logCDF,log_div (low_pos _ _).ne' (by positivity),log_pow]

theorem logCDF_nonpos (n j : ℕ) : logCDF n j ≤ 0 := by
  rw [logCDF,sub_nonpos,←log_pow]
  exact log_le_log (low_pos _ _) (by simpa [low] using mass_le (2^n) (fun x => best n x ≤ j))

theorem logCDF_lb (n j : ℕ) : -(n*log 2) ≤ logCDF n j :=
  by unfold logCDF;linarith only [log_nonneg (low_one n j)]

theorem logCDF_mono (n : ℕ) : Monotone (logCDF n) :=
  fun i k h => by
    unfold logCDF
    gcongr
    · exact low_pos ..
    · exact mass_mono le_rfl (fun _ _ h' => h'.trans h)

theorem logCDF_add (m n i j : ℕ) :
    logCDF m i + logCDF n j ≤ logCDF (m+n) (i+j) := by
  have h := log_le_log (mul_pos (low_pos _ _) (low_pos _ _)) (concat m n i j)
  rw [log_mul (low_pos _ _).ne' (low_pos _ _).ne'] at h
  unfold logCDF
  push_cast
  linarith only [h]

theorem logCDF_mul (k n j : ℕ) : k*logCDF n j ≤ logCDF (k*n) (k*j) := by
  induction k with
  | zero => simpa using logCDF_lb 0 0
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add ih le_rfl).trans (logCDF_add ..)

theorem logCDF_tilt (ht : 0 ≤ θ) (m j : ℕ) :
    logCDF m j ≤ logMoment θ m + θ*j := by
  have he : low m j * exp (-θ*j) ≤ moment m (-θ)*2^m := by
    rw [moment,avg,div_mul_cancel₀ _ (by positivity)]
    apply mass_tilt _ (fun _ => (exp_pos _).le)
    exact fun i _ hi => exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by exact_mod_cast hi) (by linarith))
  have h := log_le_log (mul_pos (low_pos m j) (exp_pos _)) he
  rw [log_mul (low_pos _ _).ne' (exp_pos _).ne',log_exp,
    log_mul (positive ht _).ne' (by positivity),log_pow] at h
  unfold logCDF logMoment
  linarith only [h]

theorem logMoment_type (ht : 0 ≤ θ) (m : ℕ) :
    ∃ j ≤ m, logMoment θ m ≤ log (m+1:ℝ) + (logCDF m j - θ*j) := by
  let f := fun j : ℕ => low m j * exp (-θ*j)
  obtain ⟨j,hj,hh⟩ := exists_max_image (range (m+1)) f
    ⟨0,mem_range.mpr (by omega)⟩
  have h : moment m (-θ)*2^m ≤ (m+1:ℝ)*f j := by
    rw [moment,avg,div_mul_cancel₀ _ (by positivity)]
    have h₀ (i : ℕ) : exp (-θ*best m i) ≤
        ∑ t ∈ range (m+1), (if best m i ≤ t then (1:ℝ) else 0)*exp (-θ*t) := by
      apply le_trans _ (single_le_sum (f:=fun t => (if best m i ≤ t then (1:ℝ) else 0)*exp (-θ*t))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le (best_bound m i))))
      simp
    apply le_trans (sum_le_sum (fun i _ => h₀ i))
    rw [sum_comm]
    apply le_trans _ (le_of_eq (show (∑ _ ∈ range (m+1), f j) = (m+1:ℝ)*f j by simp))
    refine sum_le_sum fun t h₁ => ?_
    apply le_trans _ (hh t h₁)
    unfold f low
    rw [mass_eq,sum_mul]
    exact le_of_eq (sum_congr rfl fun i _ => by by_cases h : best m i ≤ t <;> simp [h])
  have hl := log_le_log (mul_pos (positive ht m) (by positivity)) h
  unfold f at hl
  rw [log_mul (positive ht _).ne' (by positivity),log_pow,log_mul
    (by positivity) (mul_pos (low_pos _ _) (exp_pos _)).ne',
    log_mul (low_pos _ _).ne' (exp_pos _).ne',log_exp] at hl
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),?_⟩
  unfold logMoment logCDF
  linarith only [hl]

theorem logCDF_pressure (ht : 0 ≤ θ) {n j : ℕ}
    (hn : 0 < n) (hj : j ≤ p*n) :
    logCDF n j/n ≤ pressure θ + θ*p := by
  apply le_trans (div_le_div_of_nonneg_right (logCDF_tilt ht n j) (by positivity))
  rw [add_div]
  exact add_le_add (logMoment_le ht hn) ((div_le_iff₀ (by positivity)).mpr
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hj ht))

theorem envelope_bdd (hp : 0 ≤ p) :
    BddBelow (Set.range (fun θ : Set.Ici (0:ℝ) => pressure θ + θ.val*p)) := by
  refine ⟨logCDF 1 0/1,?_⟩
  rintro _ ⟨θ,rfl⟩
  simpa using logCDF_pressure θ.property (Nat.one_pos) (j:=0) (by simp [hp])

theorem envelope_le (hp : 0 ≤ p) (ht : 0 ≤ θ) :
    envelope p ≤ pressure θ + θ*p :=
  ciInf_le (f:=fun u : Set.Ici (0:ℝ) => pressure u + u.val*p) (envelope_bdd hp) ⟨θ,ht⟩

theorem logCDF_upper (hp : 0 ≤ p) (hn : 0 < n) :
    logCDF n ⌊p*n⌋₊ ≤ n*envelope p := by
  rw [mul_comm _ (envelope p),←div_le_iff₀ (by positivity)]
  letI : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩⟩
  exact le_ciInf fun θ => logCDF_pressure θ.property hn (Nat.floor_le (by positivity))

theorem type_test (hk : 1 ≤ K) (hd : PolynomialDomination K) (hp : 0 ≤ p)
    {m : ℕ} (hm : 0 < m) (ht : 0 ≤ θ) :
    ∃ j ≤ m, m*envelope p - (log K + 3*log (m+1:ℝ)) ≤ logCDF m j + θ*(p*m-j) := by
  obtain ⟨j,hj,h⟩ := logMoment_type ht m
  refine ⟨j,hj,?_⟩
  have hh := (pressure_bound hk hd ht hm).2
  rw [←add_div,le_div_iff₀ (by positivity)] at hh
  linarith only [h,hh,mul_le_mul_of_nonneg_left (envelope_le hp ht) (Nat.cast_nonneg m)]

end Bounds.BasinMean
