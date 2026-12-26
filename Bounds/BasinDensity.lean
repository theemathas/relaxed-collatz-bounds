import Bounds.BasinStop

/-!
# Natural densities of invariant sets

The convergence is uniform over **all** invariant sets. Here an
invariant set is any union of ordinary Collatz coalescence classes.
-/
noncomputable section
namespace Bounds.Basin
open Real Finset Density Prefix Filter
open scoped Classical

variable {P : ℕ → Prop} {T N : ℕ} {ε : ℝ}

def density (P : ℕ → Prop) : ℝ :=
  if hp : Stable P then Classical.choose (odd_tendsto hp) else 0

theorem odd_limit (hp : Stable P) : Tendsto (freq P) atTop (nhds (density P)) := by
  rw [density,dif_pos hp]
  exact Classical.choose_spec (odd_tendsto hp)

theorem bounds (hp : Stable P) : 0 ≤ density P ∧ density P ≤ 1 :=
  ⟨ge_of_tendsto' (odd_limit hp) (freq_nn P),le_of_tendsto' (odd_limit hp) (freq_le P)⟩

theorem Flat.limit (h : Flat T ε) (hp : Stable P) (hn : T ≤ N) :
    |freq P N - density P| ≤ ε := by
  have h₁ := ge_of_tendsto ((odd_limit hp).add_const ε)
    ((eventually_ge_atTop T).mono fun M hm => h N M hn hm P hp)
  have h₂ := le_of_tendsto (odd_limit hp)
    ((eventually_ge_atTop T).mono fun M hm => h M N hm hn P hp)
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

private theorem pair (hp : Stable P) (N : ℕ) :
    mass (2*N) P = mass N P + mass N (fun i => P (2*i+1)) := by
  rw [mass_eq,mass_eq,mass_eq,sum_even_odd]
  congr 1
  exact sum_congr rfl fun i _ => by
    have h : P (2*i) ↔ P i := (hp _).symm.trans (by simp [ordinary])
    simp [h]

private theorem pair_extra (hp : Stable P) (N : ℕ) :
    ∃ r : ℝ, |r| ≤ 1 ∧
    mass N P - density P * N =
      (mass (N/2) P - density P * (↑(N/2:ℕ):ℝ)) +
      (mass (N/2) (fun i => P (2*i+1)) - density P * (↑(N/2:ℕ):ℝ)) + r := by
  let m := N/2
  have h : N=2*m ∨ N=2*m+1 := by unfold m; omega
  change ∃ r : ℝ, _ ∧ _ = (mass m P - density P * m) +
    (mass m (fun i => P (2*i+1)) - density P * m) + r
  rcases h with h|h
  · refine ⟨0,by norm_num,?_⟩
    conv_lhs => rw [h,pair hp]
    push_cast
    ring
  refine ⟨(if P (2*m) then 1 else 0)-density P,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := bounds hp
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  conv_lhs => rw [h,mass_eq,sum_range_succ,←mass_eq,pair hp]
  push_cast
  ring

theorem Flat.count (h : Flat T ε) (hp : Stable P) (he : 0 ≤ ε) (ht : 1 ≤ ε*T) (N : ℕ) :
    |mass N P - density P * N| ≤ 2*ε*N + 2*T + 1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hc := bounds hp
    by_cases hn : N < 2*T ∨ N < 2
    · apply abs_le.mpr
      have hl := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) N) hc.2
      have h₀ : (N:ℝ) ≤ 2*T+1 := by exact_mod_cast (show N ≤ 2*T+1 by omega)
      constructor <;> linarith only [mass_le N P,mass_nonneg N P,hl,h₀,
        mul_nonneg hc.1 (Nat.cast_nonneg (α:=ℝ) N),show 0 ≤ ε*N by positivity]
    let m := N/2
    have hm : 0 < m := by unfold m; omega
    have hm' : T ≤ m := by unfold m; omega
    have hs := ih m (by unfold m;omega)
    have ho : |mass m (fun i => P (2*i+1)) - density P * m| ≤ ε*m := by
      have he' := mul_le_mul_of_nonneg_right (h.limit hp hm') (Nat.cast_nonneg (α:=ℝ) m)
      have hx := abs_mul (freq P m-density P) (m:ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)] at hx
      rw [←hx,sub_mul,freq,div_mul_cancel₀ _ (by positivity)] at he'
      exact he'
    obtain ⟨r,hr,h'⟩ := pair_extra hp N
    have hml : 2*(m:ℝ) ≤ N := by exact_mod_cast (show 2*m≤N by unfold m;omega)
    have htm := ht.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr hm') he)
    rw [h']
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) hr)
    linarith only [hs,ho,htm,mul_le_mul_of_nonneg_left hml he]

theorem positive_mass (N : ℕ) (P : ℕ → Prop) :
    |mass N (fun i => P (i+1)) - mass N P| ≤ 1 := by
  have he : mass N (fun i => P (i+1)) + (if P 0 then 1 else 0) =
      mass N P + (if P N then 1 else 0) := by
    trans mass (N+1) P
    · rw [mass_eq,mass_eq,sum_range_succ']
    rw [mass_eq,mass_eq,sum_range_succ]
  split_ifs at he <;> apply abs_le.mpr <;> constructor <;> linarith only [he]

theorem Flat.accuracy (h : Flat T ε) (hp : Stable P) (he : 0 ≤ ε)
    (ht : 1 ≤ ε*T) (hn : 2*T+2 ≤ ε*N) (hN : 0 < N) :
    |mass N (fun i => P (i+1))/N - density P| ≤ 3*ε := by
  rw [show mass N (fun i => P (i+1))/N-density P =
      (mass N (fun i => P (i+1))-density P*N)/N by field_simp,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),div_le_iff₀ (by positivity)]
  have hall := abs_le.mp (h.count hp he ht N)
  have ht' := abs_le.mp (positive_mass N P)
  apply abs_le.mpr
  constructor <;> linarith only [hall.1,hall.2,ht'.1,ht'.2,hn]

/-- The convergence is uniform in the choice of invariant set. -/
theorem uniform {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ → Prop, Stable P →
      |mass N (fun i => P (i+1))/N - density P| < δ := by
  let ε := δ/4
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨A,hA⟩ := odd_uniform he
  obtain ⟨B,hB⟩ := exists_nat_gt (1/ε)
  let T := A+B
  have ht : 1 ≤ ε*T := by
    have hl : (B:ℝ) ≤ T := by exact_mod_cast Nat.le_add_left B A
    linarith only [(div_lt_iff₀ he).mp hB,mul_le_mul_of_nonneg_left hl he.le]
  have hf : Flat T ε := by
    intro M N hm hn P hp
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
      (hA M N (by unfold T at hm;omega) (by unfold T at hn;omega) P hp))
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((2*T+2)/ε))] with N hN hn P hp
  have hu : 2*T+2 ≤ ε*N := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp hn
  exact (hf.accuracy hp he.le ht hu hN).trans_lt (by unfold ε;linarith only [h])

theorem limit (hp : Stable P) :
    Tendsto (fun N : ℕ => mass N (fun i => P (i+1))/N) atTop (nhds (density P)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [uniform he] with N hn
  rw [Real.dist_eq]
  exact hn _ hp

def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, ordinary^[k] n = 1

theorem stable_one : Stable ReachesOne := by
  intro x
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+1,by rw [Function.iterate_succ_apply,h]⟩
  rintro ⟨_|k,h⟩
  · change x = 1 at h
    subst x
    exact ⟨2,by decide⟩
  exact ⟨k,by simpa only [Function.iterate_succ_apply] using h⟩

/-- Existence of the ordinary convergence density, without identifying its value. -/
theorem collatz_density :
    ∃ c : ℝ, Tendsto (fun N : ℕ => mass N (fun i => ReachesOne (i+1))/N) atTop (nhds c) :=
  ⟨_,limit stable_one⟩

#print axioms uniform
#print axioms collatz_density

end Bounds.Basin
