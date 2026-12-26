import Bounds.RothAux

/-! Combine a variable-degree index theorem and its auxiliary-polynomial
estimate. If there are arbitrarily large counterexamples we may choose
the scales first, then balance the degrees exactly by their product. -/

noncomputable section
namespace Bounds.Roth
open Finset Real Filter Ridout

variable {r s n K C : ℕ}

private lemma log_den (hr : 0 < r) (hs : 0 < s) {M : ℕ}
    (hm : 1 ≤ M) (p : Point r s C M) :
    (M:ℝ)-1 ≤ log (p.x.den:ℝ) := by
  have hx : p.x ≠ 1 := by
    intro he
    have h' : (p.Y:ℚ)/p.X = 1 := he
    have := (div_eq_one_iff_eq (by exact_mod_cast p.hx.ne' : (p.X:ℚ) ≠ 0)).mp h'
    exact p.hn (by exact_mod_cast this.symm)
  have hd : (0:ℝ) < p.x.den := by exact_mod_cast p.x.den_pos
  have hn : p.x.num - (p.x.den:ℤ) ≠ 0 := by
    intro he
    apply hx
    rw [← Rat.num_div_den p.x]
    exact (div_eq_one_iff_eq (by exact_mod_cast p.x.den_pos.ne')).mpr
      (by exact_mod_cast sub_eq_zero.mp he)
  have h₁ : 1 ≤ |(p.x:ℝ)-1| * p.x.den := by
    rw [Rat.cast_def,div_sub_one hd.ne',abs_div,abs_of_pos hd,div_mul_cancel₀ _ hd.ne']
    exact_mod_cast Int.one_le_abs hn
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (p.error hr hs) hd.le)
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),one_mul] at h₂
  exact (p.bounds hr hs hm).2.2.1.trans ((le_log_iff_exp_le hd).mpr h₂)

private lemma select_scales (h : ∃ᶠ m : ℕ in atTop, ¬Gap r s C m) (T K n : ℕ) :
    ∃ M : Fin n → ℕ, (∀ i, T ≤ M i) ∧ (∀ i j, i < j → K*M i ≤ M j) ∧
      ∀ i, ¬Gap r s C (M i) := by
  choose f hf hg using frequently_atTop.mp h
  let g : ℕ → ℕ := Nat.rec (f T) (fun _ z => f (max T ((K+1)*z)))
  have step (a : ℕ) : (K+1)*g a ≤ g (a+1) :=
    (le_max_right _ _).trans (hf _)
  have hmono : Monotone g := monotone_nat_of_le_succ fun a =>
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)).trans (step a)
  refine ⟨fun i => g i.val, fun i => (hf T).trans (hmono (Nat.zero_le i.val)),
    fun i j hij => (Nat.mul_le_mul_right _ (Nat.le_succ K)).trans
      ((step i.val).trans (hmono hij)), ?_⟩
  intro i
  cases i with
  | mk i hi =>
    cases i with
    | zero => exact hg T
    | succ a => exact hg _

private lemma balance {M : Fin n → ℕ} (hn : 0 < n)
    (hM : ∀ i, (1000+4*K)*(n+1) ≤ M i) (hg : ∀ i j, i < j → K*M i ≤ M j) :
    ∃ (N : ℕ) (d : Fin n → ℕ), 0 < N ∧ (∀ i, d i * M i = N) ∧
      (∀ i, 0 < d i) ∧ (∀ i j, i < j → K*d j ≤ d i) ∧
      (1000+4*K)*(1+∑ i, d i) ≤ N := by
  let N := ∏ i, M i
  let d (i) := N / M i
  have hm (i) : 0 < M i := lt_of_lt_of_le (by positivity) (hM i)
  have hN : 0 < N := prod_pos fun i _ => hm i
  have hd (i) : d i * M i = N := Nat.div_mul_cancel (dvd_prod_of_mem _ (mem_univ i))
  have hp (i) : 0 < d i := Nat.pos_of_mul_pos_right ((hd i).symm ▸ hN)
  refine ⟨N,d,hN,hd,hp,?_,?_⟩
  · intro i j hij
    apply Nat.le_of_mul_le_mul_right _ (hm i)
    rw [hd i,mul_comm K,mul_assoc,← hd j]
    exact Nat.mul_le_mul_left _ (hg i j hij)
  let T := (1000+4*K)*(n+1)
  have h₀ : T ≤ N := (hM ⟨0,hn⟩).trans
    ((Nat.le_mul_of_pos_left _ (hp _)).trans_eq (hd _))
  have hs : (∑ i, d i)*T ≤ n*N := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _ : Fin n, N :=
        sum_le_sum fun i _ => (Nat.mul_le_mul_left _ (hM i)).trans_eq (hd i)
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
  calc
    _ = T + (∑ i, d i)*T := by unfold T; ring
    _ ≤ N + n*N := Nat.add_le_add h₀ hs
    _ = _ := by ring

/-- A pair of abstract inputs suffices for all sufficiently large
scales. The bases need not be coprime. -/
theorem eventual_gap (hi : IndexTheorem) (h : Auxiliary)
    (hr : 0 < r) (hs : 0 < s) (C : ℕ) : ∀ᶠ M : ℕ in atTop, Gap r s C M := by
  let P := (2*C+1:ℝ)
  let ε := 1/(16*P)
  have hp : 0 < P := by unfold P; positivity
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (10/ε^2)
  have hn' : 10 ≤ ε^2*n := ((div_lt_iff₀' (by positivity)).mp hn).le
  have hn₀ : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) hn)
  obtain ⟨K,hK⟩ := hi n ε he
  by_contra hbad
  obtain ⟨M,hM,hg,hfail⟩ :=
    select_scales (not_eventually.mp hbad) ((1000+4*K)*(n+1)) K n
  obtain ⟨N,d,hN,hd,hd',hg',hsize⟩ := balance hn₀ hM hg
  have h₁ (i) : 1 ≤ M i := lt_of_lt_of_le (by positivity) (hM i)
  have h₂ (i) : (d i:ℝ)*M i = N := by exact_mod_cast hd i
  have h₃ : (1000+4*(K:ℝ))*(1+∑ i, (d i:ℝ)) ≤ N := by exact_mod_cast hsize
  let p (i) := Classical.choice (point (hfail i))
  have hden (i) : (K:ℝ)*(1+∑ j, (d j:ℝ)) ≤ d i * log (p i).x.den := by
    have hl := mul_le_mul_of_nonneg_left (log_den hr hs (h₁ i) (p i))
      (Nat.cast_nonneg (d i))
    have hdi : (d i:ℝ) ≤ ∑ j, (d j:ℝ) :=
      single_le_sum (fun j _ => Nat.cast_nonneg (d j)) (mem_univ i)
    have hk' : 0 ≤ (K:ℝ)*(1+∑ j, (d j:ℝ)) := by positivity
    linarith only [h₃,hl,h₂ i,hdi,hk',Nat.cast_nonneg (α:=ℝ) (d i)]
  have hc := h he hn' hK hr hs d M (P*N) p hd' hg' hden (by positivity)
    h₁ (fun i => by rw [h₂])
  have hsum : (∑ i, (d i:ℝ)*M i) = n*(N:ℝ) := by simp [h₂]
  have hsmall : 8*(P*N)*ε*n = (n:ℝ)*N/2 := by unfold ε; field_simp; ring
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn₀
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hk' : 0 ≤ (K:ℝ)*(1+∑ j, (d j:ℝ)) := by positivity
  linarith only [hc,hsum,hsmall,h₃,hk',hN',le_mul_of_one_le_left hN'.le hn₁]

end Bounds.Roth
