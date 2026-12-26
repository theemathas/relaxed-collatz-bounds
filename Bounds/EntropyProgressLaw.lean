import Bounds.ProgressInterface

/-! A recursive binary split passes an odd-input visit estimate to
all samples of a ternary progression. The side containing the odd
inputs is discharged immediately, and the even side is resampled at
a smaller size. -/

noncomputable section
namespace Bounds.Progress
open Real Density Finset
open scoped Classical

private def Late (z : ℕ) (W : ℝ) (x : ℕ) : Prop :=
  ¬ ∃ t : ℕ, (t:ℝ) ≤ W ∧ Prefix.ordinary^[t] x ≤ 2^z

variable {z M T j : ℕ} {W W' V U : ℝ}

private lemma down (hw : W+1 ≤ W') {x : ℕ} (hx : Late z W' (2*x)) : Late z W x := by
  rintro ⟨t,ht,hh⟩
  apply hx
  refine ⟨t+1,by push_cast; linarith only [hw,ht],?_⟩
  have h₀ : Prefix.ordinary (2*x) = x := by simp [Prefix.ordinary]
  rwa [Function.iterate_succ_apply,h₀]

private lemma mono (hw : W ≤ W') {x : ℕ} (hx : Late z W' x) : Late z W x := by
  rintro ⟨t,ht,hh⟩
  exact hx ⟨t,ht.trans hw,hh⟩

private lemma shift {P Q : ℕ → Prop} {s R : ℕ}
    (hs : s ≤ 1) (h : ∀ i, P i → Q (i+s)) : mass R P ≤ mass (R+1) Q := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun i => i+s)
  · intro i hi
    obtain ⟨ht,hp⟩ := mem_filter.mp (mem_coe.mp hi)
    have hi := mem_range.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h i hp⟩
  intro i _ j _ hij
  exact Nat.add_right_cancel hij

private lemma even_half (hj : j ≤ 3*T) (he : j%2=0) (hw : W+1 ≤ W')
    (hv : ∀ q ≤ 2*T, mass (M+1) (fun x => Late z W (T*x+q)) ≤ V) :
    mass M (fun x => Late z W' (T*(2*x)+j)) ≤ V := by
  refine le_trans ?_ (hv (j/2) (by omega))
  apply mass_mono (Nat.le_succ _)
  intro x _ hx
  rw [show T*(2*x)+j = 2*(T*x+j/2) by rw [mul_left_comm T, mul_add 2 (T*x)]; omega] at hx
  exact down hw hx

private lemma odd_half (hj : j ≤ 3*T) (he : j%2=1) (hw : W+1 ≤ W')
    (hu : ∀ q < T, mass (M+1) (fun x => Late z W (2*(T*x+q)+1)) ≤ U) :
    mass M (fun x => Late z W' (T*(2*x)+j)) ≤ U := by
  obtain ⟨q,s,hq,hs,hj'⟩ : ∃ q s : ℕ, q < T ∧ s ≤ 1 ∧ j = 2*(T*s+q)+1 := by
    by_cases hk : j/2 < T
    · exact ⟨j/2,0,hk,by decide,by simp; omega⟩
    · exact ⟨j/2-T,1,by omega,le_rfl,by rw [mul_one]; omega⟩
  refine le_trans ?_ (hu q hq)
  apply shift hs
  intro x hx
  rw [show T*(2*x)+j = 2*(T*(x+s)+q)+1 by rw [hj']; ring] at hx
  exact mono (by linarith only [hw] : W ≤ W') hx


private lemma halve (hj : j ≤ 2*T) (ht : T%2=1) (hw : W+1 ≤ W')
    (hv : ∀ q ≤ 2*T, mass (M/2+2) (fun x => Late z W (T*x+q)) ≤ V)
    (hu : ∀ q < T, mass (M/2+2) (fun x => Late z W (2*(T*x+q)+1)) ≤ U) :
    mass M (fun x => Late z W' (T*x+j)) ≤ V+U := by
  let P := fun x => Late z W' (T*x+j)
  refine (mass_mono (P:=P) (Q:=P) (show M ≤ 2*(M/2+1) by omega) (fun _ _ h => h)).trans ?_
  rw [mass_eq,sum_even_odd]
  have h : mass (M/2+1) (fun x => Late z W' (T*(2*x)+j)) +
      mass (M/2+1) (fun x => Late z W' (T*(2*x)+(T+j))) ≤ V+U := by
    by_cases he : j%2=0
    · exact add_le_add (even_half (by omega) he hw hv)
        (odd_half (by omega) (by omega) hw hu)
    rw [add_comm V]
    exact add_le_add (odd_half (by omega) (by omega) hw hu)
      (even_half (by omega) (by omega) hw hv)
  rw [mass_eq,mass_eq] at h
  simpa only [P,mul_add,mul_one,add_assoc] using h

private def window (T M : ℕ) (u : ℝ) : ℝ :=
  benchmark * log (T*M:ℕ) + 10^12 * √(u*log (T*M:ℕ))

private lemma time (ht : 0 < T) {R : ℕ} (hr : 0 < R) (hm : 4*R ≤ 3*M)
    {u : ℝ} (hu : 0 ≤ u) : window T R u + 1 ≤ window T M u := by
  have hr' : (0:ℝ) < (T*R:ℕ) := by positivity
  have hx : (4/3:ℝ) * (T*R:ℕ) ≤ (T*M:ℕ) := by
    have h₀ : 4*(R:ℝ) ≤ 3*M := by exact_mod_cast hm
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) T)]
  have hl := log_le_log (by positivity) hx
  rw [log_mul (by norm_num) hr'.ne'] at hl
  have hpos : 0 < log (4/3) := log_pos (by norm_num)
  have h₁ : benchmark * log (4/3) = 3 := div_mul_cancel₀ _ hpos.ne'
  have h₂ := mul_le_mul_of_nonneg_left hl benchmark_pos.le
  have h₃ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (show log (T*R:ℕ) ≤ log (T*M:ℕ) by linarith only [hl,hpos]) hu)
  unfold window
  linarith only [h₁,h₂,h₃]


private def err (a δ : ℝ) (N z : ℕ) : ℝ :=
  exp (-a*z) + δ + 1/log N

variable {N : ℕ} {a u δ : ℝ}

private lemma tail (hn : 0 < log (N:ℝ)) (hδ : 0 < δ)
    (h : log ((M/2+2:ℕ):ℝ) < log N / 2) : (M:ℝ) ≤ 4*N*err a δ N z := by
  have h₀ : 0 < (N:ℝ) := by
    by_contra! hv
    have hz : (N:ℝ) = 0 := le_antisymm hv (by positivity)
    simp [hz] at hn
  have h₁ : (M:ℝ) ≤ 2 * exp (log N / 2) := by
    have hr := Real.exp_lt_exp.mpr h
    rw [Real.exp_log (by positivity)] at hr
    exact le_trans (show (M:ℝ) ≤ 2 * ((M/2+2:ℕ):ℝ) by
      exact_mod_cast (show M ≤ 2*(M/2+2) by omega))
      (mul_le_mul_of_nonneg_left hr.le (by norm_num))
  have h₂ : log (N:ℝ) ≤ 2 * exp (log N / 2) := by
    linarith only [Real.add_one_le_exp (log (N:ℝ)/2)]
  have h₃ : (M:ℝ) * log N ≤ 4 * N := by
    refine (mul_le_mul h₁ h₂ hn.le (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← exp_add,add_halves,exp_log h₀]
    norm_num
  refine ((le_div_iff₀ hn).mpr h₃).trans ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

private lemma err_le {R : ℕ} (hn : 0 < log (N:ℝ)) (hδ : 0 < δ)
    (hr : log N / 2 ≤ log (R:ℝ)) : err a δ R z ≤ 2*err a δ N z := by
  have h := one_div_le_one_div_of_le (by positivity : 0 < log (N:ℝ)/2) hr
  rw [div_div_eq_mul_div,mul_comm (1:ℝ),mul_div_assoc] at h
  unfold err
  linarith only [h,Real.exp_pos (-a*z),show 0 < δ by positivity]


private lemma all_late {K : ℝ} (ht : 0 < T) (ht' : T%2 = 1)
    (hn : 16 ≤ log (N:ℝ)) (hu : 0 < u) (hk : 0 < K) (hδ : 0 < δ)
    (ho : ∀ R : ℕ, log N / 2 ≤ log (R:ℝ) → ∀ q < T,
      mass R (fun x => Late z (window T R u) (2*(T*x+q)+1)) ≤ (R:ℝ)*K*err a δ R z)
    (M j : ℕ) (hj : j ≤ 2*T) :
    mass M (fun x => Late z (window T M u) (T*x+j)) ≤
      (M:ℝ)*(6*K)*err a δ N z + 4*N*err a δ N z := by
  have hn' : 0 < log (N:ℝ) := by linarith only [hn]
  have he : 0 < err a δ N z := by unfold err; positivity
  induction M using Nat.strong_induction_on generalizing j with
  | h M ih =>
    let R := M/2+2
    by_cases hr : log N / 2 ≤ log (R:ℝ)
    · have hp : 0 < R := by unfold R; omega
      have h₀ : 9 ≤ R := by
        have h : (9:ℝ) ≤ R := by
          linarith only [hr,hn,log_le_sub_one_of_pos (show (0:ℝ)<R by positivity)]
        exact_mod_cast h
      have hm : 4*R ≤ 3*M := by unfold R at *; omega
      have h₁ : R < M := by omega
      have heven := ih R h₁
      have hodd (q : ℕ) (hq : q < T) :
          mass R (fun x => Late z (window T R u) (2*(T*x+q)+1)) ≤
            (R:ℝ)*K*(2*err a δ N z) :=
        (ho R hr q hq).trans (mul_le_mul_of_nonneg_left (err_le hn' hδ hr) (by positivity))
      refine (halve hj ht' (time ht hp hm hu.le) heven hodd).trans ?_
      have hm' : 4*(R:ℝ) ≤ 3*M := by exact_mod_cast hm
      linarith only [mul_le_mul_of_nonneg_right hm'
        (show 0 ≤ K * err a δ N z by positivity)]
    · exact (mass_le ..).trans ((tail hn' hδ (not_le.mp hr)).trans
        (le_add_of_nonneg_left (by positivity)))


private def general (f : ℝ → ℝ) : Prop :=
  ∃ B U a K : ℝ, 1 ≤ B ∧ 1 ≤ U ∧ 0<a ∧ 0<K ∧
    ∀ (N e j z : ℕ) (u : ℝ), U ≤ u → B*(e+1:ℝ) ≤ log N → j ≤ 2*3^e →
    Density.mass N (fun x => ¬ ∃ t : ℕ,
      (t:ℝ) ≤ Density.benchmark * log (3^e*N:ℕ) + 10^14 * √(u*log (3^e*N:ℕ)) ∧
      Prefix.ordinary^[t] (3^e*x+j) ≤ 2^z) ≤ (N:ℝ)*K*(exp (-a*z) + f u + 1/log N)

private def general_odd (f : ℝ → ℝ) : Prop :=
  ∃ B U a K : ℝ, 1 ≤ B ∧ 1 ≤ U ∧ 0<a ∧ 0<K ∧
    ∀ (N e j z : ℕ) (u : ℝ), U ≤ u → B*(e+1:ℝ) ≤ log N → j < 3^e →
    Density.mass N (fun x => ¬ ∃ t : ℕ,
      (t:ℝ) ≤ Density.benchmark * log (3^e*N:ℕ) + 10^12 * √(u*log (3^e*N:ℕ)) ∧
      Prefix.ordinary^[t] (2*(3^e*x+j)+1) ≤ 2^z) ≤ (N:ℝ)*K*(exp (-a*z) + f u + 1/log N)

/-- Removing initial halvings preserves the error order for every
residue offset from zero through twice the modulus. -/
private theorem transfer (f : ℝ → ℝ) (hf : ∀ u, 0 < u → 0 < f u) :
    general_odd f → general f := by
  rintro ⟨B,U,a,K,hb,hU,ha,hk,ho⟩
  refine ⟨16*B,U,a,6*K+4,by linarith only [hb],hU,ha,by positivity,?_⟩
  intro N e j z u hu hn hj
  have h₀ : 1 ≤ B*(e+1:ℝ) :=
    one_le_mul_of_one_le_of_one_le hb (by simp)
  have h₁ : 16 ≤ log (N:ℝ) := by linarith only [hn,h₀]
  have h₂ : 0 < u := by linarith only [hu,hU]
  have h₃ (R : ℕ) (hr : log N / 2 ≤ log (R:ℝ)) (q : ℕ) (hq : q < 3^e) :
      mass R (fun x => Late z (window (3^e) R u) (2*(3^e*x+q)+1)) ≤
        (R:ℝ)*K*err a (f u) R z :=
    ho R e q z u hu (by linarith only [hn,h₀,hr]) hq
  have ht : 3^e%2 = 1 := by
    clear * - e
    induction e with
    | zero => decide
    | succ e ih => rw [pow_succ,Nat.mul_mod,ih]
  have hh := all_late (by positivity) ht h₁ h₂ hk (hf u h₂) h₃ N j hj
  refine (mass_mono le_rfl ?_).trans (hh.trans_eq ?_)
  · intro x _ hx
    apply mono _ hx
    unfold window
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _)) _
  · unfold err
    ring

theorem of_odd : OddLaw → ProgressLaw :=
  transfer (fun u => 1/u^3) (fun u hu => by positivity)

theorem of_strong : OddStrong → StrongLaw :=
  transfer (fun u => exp (-u)) (fun _ _ => exp_pos _)

end Bounds.Progress
