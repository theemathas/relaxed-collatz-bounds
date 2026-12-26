import Bounds.BasinPressureCDF

/-!
# Two threshold values suffice in one-dimensional exponential duality

A finite, elementary separation argument. At most one copy of the
longer-up word is lost to integral rounding, regardless of the
number of times a block is repeated.
-/
noncomputable section
namespace Bounds.BasinMean
open Real Density Rejoin Finset Filter
open scoped Classical Topology

private theorem to_low {m : ℕ} {f : ℕ → ℝ} {x z B : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ B)
    (h : ∀ θ : ℝ, 0 ≤ θ → ∃ j ≤ m, z ≤ f j + θ*(x-j))
    (hh : ∀ j ≤ m, x < (j:ℝ) → (f j-z)/(j-x) ≤ B) :
    ∃ i ≤ m, (i:ℝ) ≤ x ∧ z ≤ f i + B*(x-i) := by
  by_contra! h'
  let S := (range (m+1)).filter (fun i : ℕ => (i:ℝ) ≤ x)
  let F := fun i : ℕ => z-(f i + B*(x-i))
  obtain ⟨i,hi,hmin⟩ := exists_min_image S F ⟨0,by simp [S,hx]⟩
  obtain ⟨him,hi'⟩ := mem_filter.mp hi
  have he : 0 < F i := sub_pos.mpr (h' i (Nat.le_of_lt_succ (mem_range.mp him)) hi')
  let δ := F i/(x+1)
  have hd : 0 < δ := div_pos he (by positivity)
  obtain ⟨j,hj,h₁⟩ := h (B+δ) (by positivity)
  rcases le_or_gt (j:ℝ) x with h₂|h₂
  · have hu := hmin j (mem_filter.mpr ⟨mem_range.mpr (by omega),h₂⟩)
    have he' : δ*(x+1) = F i := div_mul_cancel₀ _ (by positivity)
    unfold F at hu he'
    linarith only [hu,he',h₁,hd,mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) j)]
  have h₃ := (div_le_iff₀ (sub_pos.mpr h₂)).mp (hh j hj h₂)
  linarith only [h₁,h₃,mul_pos hd (sub_pos.mpr h₂)]

theorem linear_pair {m : ℕ} {f : ℕ → ℝ} {x z : ℝ} (hx : 0 ≤ x)
    (h : ∀ θ : ℝ, 0 ≤ θ → ∃ j ≤ m, z ≤ f j + θ*(x-j)) :
    ∃ (i j : ℕ) (a : ℝ), i ≤ m ∧ j ≤ m ∧ (i:ℝ) ≤ j ∧ 0 ≤ a ∧ a ≤ 1 ∧
      (1-a)*i+a*j ≤ x ∧ z ≤ (1-a)*f i+a*f j := by
  by_cases ht : ∃ i ≤ m, (i:ℝ) ≤ x ∧ z ≤ f i
  · obtain ⟨i,hi,h₁,h₂⟩ := ht
    exact ⟨i,i,0,hi,hi,le_rfl,le_rfl,zero_le_one,by simpa using h₁,by simpa using h₂⟩
  obtain ⟨u,hu,t⟩ := h 0 le_rfl
  simp only [zero_mul,add_zero] at t
  have ht' : x < (u:ℝ) := lt_of_not_ge (fun hs => ht ⟨u,hu,hs,t⟩)
  let T := (range (m+1)).filter (fun j : ℕ => x < (j:ℝ))
  let G := fun j : ℕ => (f j-z)/(j-x)
  obtain ⟨j,hj,hh⟩ := exists_max_image T G ⟨u,mem_filter.mpr ⟨mem_range.mpr (by omega),ht'⟩⟩
  have hB : 0 ≤ G j := (div_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr ht'.le)).trans
    (hh u (mem_filter.mpr ⟨mem_range.mpr (by omega),ht'⟩))
  obtain ⟨i,hi,h₁,h₂⟩ := to_low hx hB h (fun k hk h' =>
    hh k (mem_filter.mpr ⟨mem_range.mpr (by omega),h'⟩))
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hj
  have h₅ := lt_of_le_of_lt h₁ h₄
  have hd := sub_pos.mpr h₅
  let a := (x-i)/(j-i)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₁) hd.le
  have ha' : a ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : a*(j-i) = x-i := div_mul_cancel₀ _ hd.ne'
  have he' : G j*(j-x) = f j-z := div_mul_cancel₀ _ (sub_pos.mpr h₄).ne'
  refine ⟨i,j,a,hi,Nat.le_of_lt_succ (mem_range.mp h₃),h₅.le,ha,ha',by linarith only [he],?_⟩
  linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ha'),
    congrArg (fun q => G j*q) he,congrArg (fun q => a*q) he']

variable {K θ p a z : ℝ} {n m : ℕ}

theorem mix_CDF {i j : ℕ} (hi : (i:ℝ) ≤ j)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : (1-a)*i+a*j ≤ p*m)
    (hz : z ≤ (1-a)*logCDF m i + a*logCDF m j) (k : ℕ) :
    ∃ t : ℕ, (t:ℝ) ≤ p*(k*m:ℕ) ∧ k*z - m*log 2 ≤ logCDF (k*m) t := by
  let l := ⌊k*a⌋₊
  have h₀ : (l:ℝ) ≤ k*a := Nat.floor_le (by positivity)
  have h₁ : (k:ℝ)*a < l+1 := Nat.lt_floor_add_one _
  have hk : l ≤ k := Nat.cast_le.mp
    (h₀.trans (mul_le_of_le_one_right (Nat.cast_nonneg k) ha'))
  refine ⟨(k-l)*i+l*j,?_,?_⟩
  · push_cast [Nat.cast_sub hk]
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hi)]
  have hc := logCDF_add ((k-l)*m) (l*m) ((k-l)*i) (l*j)
  rw [←add_mul,Nat.sub_add_cancel hk] at hc
  apply le_trans _ ((add_le_add (logCDF_mul (k-l) m i) (logCDF_mul l m j)).trans hc)
  rw [Nat.cast_sub hk]
  have h₂ : logCDF m j - logCDF m i ≤ m*log 2 := by
    linarith only [logCDF_nonpos m j,logCDF_lb m i]
  have h₃ := sub_nonneg.mpr (logCDF_mono m (Nat.cast_le.mp hi))
  linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right h₁.le h₃,h₂]

theorem pressure_nonpos (ht : 0 ≤ θ) : pressure θ ≤ 0 :=
  ciSup_le fun _ => div_nonpos_of_nonpos_of_nonneg (nonpositive ht _) (by positivity)

theorem envelope_nonpos (hp : 0 ≤ p) : envelope p ≤ 0 :=
  (envelope_le hp (le_refl 0)).trans (by simpa using pressure_nonpos (le_refl 0))

theorem logCDF_lower (hk : 1 ≤ K) (hd : PolynomialDomination K) (hp : 0 ≤ p)
    (n : ℕ) (hm : 0 < m) :
    n*envelope p - n*((log K+3*log (m+1:ℝ))/m) - 2*m*log 2 ≤ logCDF n ⌊p*n⌋₊ := by
  let k := n/m
  let r := n%m
  have he : k*m+r=n := by unfold k r; rw [mul_comm,add_comm,Nat.mod_add_div]
  have hkm : k*m ≤ n := Nat.div_mul_le_self n m
  obtain ⟨i,j,a,_,_,hi,ha,ha',hx,hz⟩ :=
    linear_pair (m:=m) (f:=logCDF m) (z:=m*envelope p-(log K+3*log (m+1:ℝ)))
      (by positivity : (0:ℝ) ≤ p*m) (fun θ ht => type_test hk hd hp hm ht)
  obtain ⟨t,ht,h₁⟩ := mix_CDF (p:=p) (m:=m) hi ha ha' hx hz k
  have ht' : t+0 ≤ ⌊p*n⌋₊ := by
    rw [add_zero]
    exact Nat.le_floor (ht.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hkm) hp))
  have hc := logCDF_add (k*m) r t 0
  rw [he] at hc
  apply le_trans _ (hc.trans (logCDF_mono _ ht'))
  have h₂ := mul_le_mul_of_nonpos_right (Nat.cast_le (α:=ℝ) |>.mpr hkm) (envelope_nonpos hp)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (Nat.mod_lt n hm).le)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  let F := log K+3*log (m+1:ℝ)
  have hf : 0 ≤ F := add_nonneg (log_nonneg hk)
    (mul_nonneg (by norm_num) (log_nonneg (by simp)))
  have h₄ : k*F ≤ n*(F/m) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hkm) hf
    rw [Nat.cast_mul] at ht'
    linarith only [ht']
  unfold F at h₄
  rw [Nat.cast_mul] at h₂
  change (r:ℝ)*log 2 ≤ m*log 2 at h₃
  linarith only [h₁,h₂,h₃,h₄,logCDF_lb r 0]

theorem cdf_bound (hk : 1 ≤ K) (hd : PolynomialDomination K) (hp : 0 ≤ p)
    (hn : 0 < n) (hm : 0 < m) :
    logCDF n ⌊p*n⌋₊/n ≤ envelope p ∧ envelope p ≤
      logCDF n ⌊p*n⌋₊/n + (log K+3*log (m+1:ℝ))/m + 2*m*log 2/n := by
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm (envelope p)]
    exact logCDF_upper hp hn
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<n by exact_mod_cast hn)
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  linarith only [logCDF_lower hk hd hp n hm]

#print axioms cdf_bound
end Bounds.BasinMean
