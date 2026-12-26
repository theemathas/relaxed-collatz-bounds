import Bounds.BasinPressureLimit

/-!
# A tilted median on a finite dyadic sample
-/
noncomputable section
namespace Bounds.BasinMean
open Density Real Finset Rejoin
open scoped Classical

def weight (θ : ℝ) (n : ℕ) (P : ℕ → Prop) :=
  avg n fun x => if P x then exp (-θ*best n x) else 0

def leftMass (θ : ℝ) (n t : ℕ) := weight θ n (fun x => best n x ≤ t)
def rightMass (θ : ℝ) (n t : ℕ) := weight θ n (fun x => t < best n x)

variable {θ : ℝ} {n t : ℕ}

theorem sides (θ : ℝ) (n t : ℕ) :
    leftMass θ n t + rightMass θ n t = moment n (-θ) := by
  unfold leftMass rightMass weight moment
  rw [←avg_plus]
  congr 1
  funext x
  by_cases h : best n x ≤ t
  · simp [h,not_lt_of_ge h]
  simp [h,lt_of_not_ge h]

theorem weight_cont (n : ℕ) (P : ℕ → Prop) :
    Continuous (fun θ => weight θ n P) := by
  unfold weight avg
  apply Continuous.div_const
  apply continuous_finset_sum
  intro x _
  by_cases h : P x
  · simp only [h,if_true]
    fun_prop
  simp only [h,if_false]
  exact continuous_const

theorem large_tilt (n t : ℕ) : rightMass (n*log 2) n t ≤ leftMass (n*log 2) n t := by
  let θ := n*log 2
  have ht : 0 ≤ θ := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have h₀ : best n 0 = 0 := by
    clear ht θ
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨_,p⟩ := best_run n 0
      exact Nat.eq_zero_of_le_zero ((best_le p.down).trans ih.le)
  have h₁ : 1/(2:ℝ)^n ≤ leftMass θ n t := by
    unfold leftMass weight avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (single_le_sum (f:=fun x => @ite ℝ (best n x ≤ t) (Classical.propDecidable _) (exp (-θ*best n x)) 0)
      (fun x _ => by by_cases h : best n x ≤ t <;> simp [h,(exp_pos _).le]) (mem_range.mpr (by positivity : 0<2^n)))
    simp [h₀]
  apply le_trans _ h₁
  have he : 1/(2:ℝ)^n = exp (-θ) := by
    unfold θ
    rw [exp_neg,exp_nat_mul,exp_log (by norm_num),one_div]
  rw [he]
  apply le_trans _ (avg_const n _).le
  apply avg_mono
  intro x
  simp only
  split
  next h =>
    have hb : (1:ℝ) ≤ best n x := by exact_mod_cast (show 1 ≤ best n x by omega)
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hb ht])
  exact (exp_pos _).le

theorem median (n t : ℕ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ moment n (-θ)/2 ≤ leftMass θ n t ∧
      (θ=0 ∨ moment n (-θ)/2 ≤ rightMass θ n t) := by
  by_cases h : rightMass 0 n t ≤ leftMass 0 n t
  · exact ⟨0,le_rfl,by rw [←sides 0 n t];linarith only [h],Or.inl rfl⟩
  let f (θ : ℝ) := leftMass θ n t-rightMass θ n t
  have hc : Continuous f := (weight_cont _ _).sub (weight_cont _ _)
  obtain ⟨θ,hθ,he⟩ := intermediate_value_Icc
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f (n*log 2)) from
      ⟨sub_nonpos.mpr (le_of_not_ge h),sub_nonneg.mpr (large_tilt ..)⟩)
  unfold f at he
  exact ⟨θ,hθ.1,by linarith only [he,sides θ n t],Or.inr (by linarith only [he,sides θ n t])⟩

end Bounds.BasinMean


/-! Good charge at every prefix of a single path under the tilted law. -/
noncomputable section
namespace Bounds.BasinMean
open Density Real Finset Rejoin
open scoped Classical

def atom (θ : ℝ) (i t : ℕ) := low i t / 2^i * exp (-θ*t)
def feeTilt (K : ℝ) (n : ℕ) := 4*K*(n+1:ℝ)^4
def Quality (K θ : ℝ) (n x : ℕ) :=
  ∀ i ≤ n, moment i (-θ) ≤ feeTilt K n * atom θ i (best i x)

variable {K θ : ℝ} {n i t : ℕ}

private theorem each_charge (hk : 1 ≤ K) (hd : PolynomialDomination K)
    (ht : 0 ≤ θ) (i j t : ℕ) :
    weight θ (i+j) (fun x => best i x = t) ≤
      atom θ i t * (K*(j+1:ℝ)^2 * moment j (-θ)) := by
  let L := K*(j+1:ℝ)^2
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (by simp))
  let C := exp (-θ*t)*(L*moment j (-θ))
  have hc : 0 ≤ C := mul_nonneg (exp_pos _).le
    (mul_nonneg (zero_le_one.trans hl) (moment_nonneg ..))
  have he : atom θ i t * (K*(j+1:ℝ)^2*moment j (-θ)) =
      avg i (fun d => if best i d ≤ t then C else 0) := by
    unfold atom low
    rw [mass_eq,avg]
    unfold C L
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,sum_mul,sum_mul]
    apply congrArg (fun x => x/(2:ℝ)^i)
    exact sum_congr rfl fun d _ => by by_cases h : best i d ≤ t <;> simp [h]
  rw [he,weight,avg_split]
  apply avg_local
  intro d h
  simp only [best_shift]
  by_cases hd' : best i d = t
  · simp only [hd',le_refl,if_true,←count_add,Nat.cast_add,mul_add,exp_add,avg_mul]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact decreasing_at hl i j d (fun v => hd i j d v h) (f:=fun v => exp (-θ*v))
      (fun _ _ h' => exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (by exact_mod_cast h') (by linarith))) (exp_pos _).le
  simp only [hd',if_false,avg_const]
  split <;> first | exact hc | exact le_rfl

private theorem ticket_bound (hk : 1 ≤ K) (hd : PolynomialDomination K)
    (ht : 0 ≤ θ) (hi : i ≤ n)
    (h : feeTilt K n * atom θ i t ≤ moment i (-θ)) :
    weight θ n (fun x => best i x = t) ≤ moment n (-θ)/(4*(n+1:ℝ)^2) := by
  have hh := each_charge hk hd ht i (n-i) t
  rw [Nat.add_sub_of_le hi] at hh
  have hs := log_super ht i (n-i)
  unfold logMoment at hs
  rw [←log_mul (positive ht _).ne' (positive ht _).ne',Nat.add_sub_of_le hi,
    log_le_log_iff (mul_pos (positive ht _) (positive ht _)) (positive ht _)] at hs
  apply hh.trans
  rw [le_div_iff₀ (by positivity)]
  have hK := zero_lt_one.trans_le hk
  have ht' := mul_le_mul_of_nonneg_right h (moment_nonneg (n-i) (-θ))
  apply le_trans _ (ht'.trans hs)
  have hp : 0 ≤ atom θ i t := mul_nonneg (div_nonneg (low_pos _ _).le (by positivity)) (exp_pos _).le
  have hu : ((↑(n-i:ℕ):ℝ)+1)^2 ≤ (n+1:ℝ)^2 := by gcongr;omega
  unfold feeTilt
  have hn := moment_nonneg (n-i) (-θ)
  linarith only [mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 4*K*(n+1:ℝ)^2*atom θ i t*moment (n-i) (-θ) by positivity)]
private def unusable (K θ : ℝ) (n i t : ℕ) :=
  feeTilt K n * atom θ i t < moment i (-θ)

private def pay (K θ : ℝ) (n i t x : ℕ) :=
  if unusable K θ n i t then
    @ite ℝ (best i x=t) (Classical.propDecidable _) (exp (-θ*best n x)) 0
  else 0

private theorem pay_nn (K θ : ℝ) (n i t x : ℕ) : 0 ≤ pay K θ n i t x := by
  unfold pay
  split_ifs <;> positivity

theorem select_quality (hk : 1 ≤ K) (hd : PolynomialDomination K)
    (ht : 0 ≤ θ) {P : ℕ → Prop} (h : moment n (-θ)/2 ≤ weight θ n P) :
    ∃ x, P x ∧ Quality K θ n x := by
  by_contra! hx
  have he (x : ℕ) : (if P x then exp (-θ*best n x) else 0) ≤
      ∑ i ∈ range (n+1), ∑ t ∈ range (n+1), pay K θ n i t x := by
    by_cases hp : P x
    · rw [if_pos hp]
      have hv := hx x hp
      unfold Quality at hv
      push Not at hv
      obtain ⟨i,hi,hu⟩ := hv
      apply le_trans _ (single_le_sum (f:=fun i => ∑ t ∈ range (n+1), pay K θ n i t x)
        (fun i _ => sum_nonneg (fun t _ => pay_nn ..)) (mem_range.mpr (Nat.lt_succ_of_le hi)))
      apply le_trans _ (single_le_sum (f:=fun t => pay K θ n i t x)
        (fun t _ => pay_nn ..) (mem_range.mpr (Nat.lt_succ_of_le ((best_bound i x).trans hi))))
      simp [pay,unusable,hu]
    rw [if_neg hp]
    exact sum_nonneg fun i _ => sum_nonneg fun t _ => pay_nn ..
  have havg (f : ℕ → ℕ → ℝ) :
      avg n (fun x => ∑ i ∈ range (n+1), f i x) = ∑ i ∈ range (n+1), avg n (f i) := by
    unfold avg
    rw [sum_comm]
    simp only [div_eq_mul_inv,sum_mul]
  have hh := h.trans (avg_mono n he)
  rw [havg (fun i x => ∑ t ∈ range (n+1), pay K θ n i t x)] at hh
  simp_rw [havg] at hh
  let R := moment n (-θ)/(4*(n+1:ℝ)^2)
  have hu (i : ℕ) (hi : i ∈ range (n+1)) (t : ℕ) :
      avg n (pay K θ n i t) ≤ R := by
    unfold pay
    by_cases h' : unusable K θ n i t
    · simp only [if_pos h']
      exact ticket_bound hk hd ht (Nat.le_of_lt_succ (mem_range.mp hi)) (t:=t) (le_of_lt h')
    simp only [if_neg h',avg_const]
    exact div_nonneg (positive ht n).le (by positivity)
  have hs := hh.trans (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum
    (fun t (_ : t ∈ range (n+1)) => hu i hi t)))
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  have ht' : (n+1:ℝ)*((n+1:ℝ)*R)=moment n (-θ)/4 := by
    unfold R
    field_simp
  linarith only [hs,ht',positive ht n]

end Bounds.BasinMean


/-! Interpolate the up budget by exposing complementary prefix lengths. -/
noncomputable section
namespace Bounds.BasinMean
open Density Real Rejoin
open scoped Classical

variable {θ K : ℝ} {n i t : ℕ}

private theorem jump (x m : ℕ) : best (m+1) x ≤ best m x + 1 := by
  obtain ⟨y,q⟩ := best_run m x
  obtain ⟨z,r⟩ := best_run 1 y
  exact (best_le (q.append r)).trans (Nat.add_le_add_left (best_bound 1 y) _)

private theorem between {x y : ℕ} (hx : best n x ≤ t) (hy : t < best n y) :
    ∃ i ≤ n, best i x + best (n-i) y = t := by
  have h : ∃ i : ℕ, best i x + best (n-i) y ≤ t := ⟨n,by simpa⟩
  let i := Nat.find h
  have h₁ : i ≤ n := Nat.find_min' h (by simpa)
  have h₂ : best i x + best (n-i) y ≤ t := Nat.find_spec h
  have hp : 0 < i := by
    by_contra! hi
    rw [Nat.eq_zero_of_le_zero hi,best_zero,Nat.sub_zero,zero_add] at h₂
    omega
  have h₃ := Nat.find_min h (show i-1 < i by omega)
  rw [show n-(i-1)=n-i+1 by omega] at h₃
  exact ⟨i,h₁,by have := jump y (n-i);have := best_mono (show i-1 ≤ i by omega) x;omega⟩

theorem Quality.charge {x : ℕ} (h : Quality K θ n x) (hk : 1 ≤ K) (ht : 0 ≤ θ)
    (hi : i ≤ n) :
    logMoment θ i + θ*best i x ≤ logCDF i (best i x) + log (feeTilt K n) := by
  have hK := zero_lt_one.trans_le hk
  have hf : 0 < feeTilt K n := by unfold feeTilt;positivity
  have hh := log_le_log (positive ht i) (h i hi)
  rw [atom,log_mul hf.ne' (mul_pos (div_pos (low_pos _ _) (by positivity)) (exp_pos _)).ne',
    log_mul (div_pos (low_pos _ _) (by positivity)).ne' (exp_pos _).ne',log_exp,
    log_div (low_pos _ _).ne' (by positivity),log_pow] at hh
  unfold logCDF logMoment
  linarith only [hh]

def penalty (K : ℝ) (n : ℕ) := 2*(log K+2*log (n+1:ℝ)+log (feeTilt K n))

theorem integer_lower (hk : 1 ≤ K) (hd : PolynomialDomination K) (hn : 0 < n) (t : ℕ) :
    n*envelope (t/n) ≤ logCDF n t + penalty K n := by
  obtain ⟨θ,ht,hlo,hhi⟩ := median n t
  obtain ⟨x,hx,hx'⟩ := select_quality hk hd ht (P:=fun x => best n x ≤ t) hlo
  have hp : (0:ℝ) ≤ t/n := by positivity
  have ha := mul_le_mul_of_nonneg_left (envelope_le hp ht) (Nat.cast_nonneg n)
  rw [mul_add,show (n:ℝ)*(θ*(t/n))=θ*t by field_simp] at ha
  have hb := (pressure_bound hk hd ht hn).2
  rw [←add_div,le_div_iff₀ (by positivity)] at hb
  unfold penalty
  rcases hhi with rfl|hhi
  · have he := hx'.charge hk ht le_rfl
    have hf : 1 ≤ feeTilt K n := by
      unfold feeTilt
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hk) (one_le_pow₀ (by simp))
    have h₁ := log_nonneg hk
    have h₂ := log_nonneg (show (1:ℝ)≤n+1 by simp)
    linarith only [ha,hb,he,h₁,h₂,log_nonneg hf,logCDF_mono n hx]
  obtain ⟨y,hy,hy'⟩ := select_quality hk hd ht (P:=fun y => t < best n y) hhi
  obtain ⟨i,hi,hit⟩ := between hx hy
  have he := logCDF_add i (n-i) (best i x) (best (n-i) y)
  have hf := log_sub hk hd ht i (n-i)
  rw [Nat.add_sub_of_le hi,hit] at he
  rw [Nat.add_sub_of_le hi] at hf
  have h₁ := log_le_log (by positivity : (0:ℝ) < ↑(n-i:ℕ)+1)
    (show (↑(n-i:ℕ):ℝ)+1 ≤ n+1 by gcongr;omega)
  have h₂ : θ*t = θ*(best i x + (best (n-i) y:ℝ)) := by rw [←hit,Nat.cast_add]
  linarith only [ha,hb,hf,he,h₁,h₂,hx'.charge hk ht hi,hy'.charge hk ht (Nat.sub_le n i)]

theorem integer_rate :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n → ∀ t : ℕ,
      0 ≤ n*envelope (t/n)-logCDF n t ∧
      n*envelope (t/n)-logCDF n t ≤ penalty K n := by
  obtain ⟨K,hk,hd⟩ := polynomial
  refine ⟨K,hk,?_⟩
  intro n hn t
  have h₁ := logCDF_upper (by positivity : (0:ℝ) ≤ t/n) hn
  rw [div_mul_cancel₀ _ (by positivity),Nat.floor_natCast] at h₁
  exact ⟨sub_nonneg.mpr h₁,sub_le_iff_le_add'.mpr (integer_lower hk hd hn t)⟩

#print axioms integer_rate
end Bounds.BasinMean
