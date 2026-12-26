import Bounds.ScaleInput

/-! Transfer from a resampled odd-input bound to ordinary prefixes on
every initial interval. The clock always counts single operations. -/

noncomputable section
namespace Bounds.Resample
open Real Finset Density Prefix
open scoped Classical

/-- A bound on the uniformly chosen index x of the odd input 2*x+1. -/
def OddTail (C : ℝ) : Prop :=
  ∀ A : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ z N : ℕ, fail C z N ≤ K / (z+1:ℝ)^A

/-- Visit a state of at most z+1 bits with both clock bounds
relative to the *individual* input x. At zero take the empty path. -/
def Meets (C : ℝ) (z x : ℕ) : Prop :=
  ∃ t : ℕ, log x / 20 ≤ t ∧ (t:ℝ) ≤ C * log x ∧ ordinary^[t] x ≤ 2^z

variable {C r : ℝ} {x z N : ℕ}

private theorem slack (hc : Density.benchmark < C) : 2 ≤ C*log 2 := by
  have he := (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<4/3))).mp hc
  have h₁ := log_le_log (by norm_num : (0:ℝ)<4/3) (by norm_num : (4:ℝ)/3 ≤ 2)
  linarith only [he,mul_le_mul_of_nonneg_left h₁ (benchmark_pos.trans hc).le]

private theorem small (hx : x ≤ 1) : Meets C z x := by
  have h : log x = 0 := by interval_cases x <;> simp
  exact ⟨0,by simp [h],by simp [h],hx.trans (one_le_pow₀ (by decide))⟩

private theorem even (hc : Density.benchmark < C) (h : Meets C z x) : Meets C z (2*x) := by
  by_cases hx : x = 0
  · simp [hx,small]
  obtain ⟨t,ht,ht',he⟩ := h
  have h₂ : log ((↑(2*x:ℕ)):ℝ) = log 2 + log x := by
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  refine ⟨t+1,?_,?_,?_⟩
  · rw [h₂,Nat.cast_add,Nat.cast_one]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · rw [h₂,Nat.cast_add,Nat.cast_one]
    linarith [slack hc]
  rw [Function.iterate_succ_apply,show ordinary (2*x) = x by simp [ordinary]]
  exact he

private theorem odd (hc : Density.benchmark < C) (hN : 2 ≤ N) (hx : x < N) (hl : N ≤ 2*x+1)
    (h : hit C N z x) : Meets C z (2*x+1) := by
  obtain ⟨t,ht,ht',he⟩ := h
  have hi : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lo : log N ≤ log (↑(2*x+1:ℕ)) := log_le_log hi (by exact_mod_cast hl)
  have up : log (↑(2*x+1:ℕ)) ≤ log (N*N:ℝ) := by
    apply log_le_log (by positivity)
    exact_mod_cast (show 2*x+1 ≤ N*N by nlinarith)
  rw [log_mul hi.ne' hi.ne'] at up
  exact ⟨t,by linarith,ht'.trans
    (mul_le_mul_of_nonneg_left lo (benchmark_pos.trans hc).le),he⟩

private theorem restrict_mass {M N : ℕ} (P : ℕ → Prop) :
    mass M (fun x => x < N ∧ P x) ≤ mass N P := by
  unfold mass
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  simp only [mem_filter,mem_range] at hx ⊢
  exact hx.2

private theorem odd_mass (hc : Density.benchmark < C) (hr : 0 ≤ r)
    (h : ∀ N : ℕ, fail C z N ≤ r) (d : ℕ) :
    mass (2^d) (fun x => ¬ Meets C z (2*x+1)) ≤ 2*(2:ℝ)^d*r := by
  induction d with
  | zero =>
    rw [mass_zero]
    · positivity
    intro x hx hm
    rw [pow_zero] at hx
    exact hm (small (by omega))
  | succ d ih =>
    let N := 2^(d+1)
    have hN : 2 ≤ N := le_self_pow₀ (by decide) (by omega)
    have ht : mass N (fun x => ¬ hit C N z x) ≤ r*N :=
      (div_le_iff₀ (by exact_mod_cast (show 0 < N by omega) : 0 < (N:ℝ))).mp (h N)
    have hs := le_trans (restrict_mass (M:=N) (fun x => ¬ Meets C z (2*x+1))) ih
    apply le_trans _ ((mass_or N _ _).trans (add_le_add hs ht) |>.trans ?_)
    · apply mass_mono le_rfl
      intro x hx hm
      by_cases hl : x < 2^d
      · exact .inl ⟨hl,hm⟩
      exact .inr (fun hhit => hm (odd hc hN hx
        (by unfold N; rw [pow_succ']; omega) hhit))
    unfold N
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)

private theorem dyadic (hc : Density.benchmark < C) (hr : 0 ≤ r)
    (h : ∀ N : ℕ, fail C z N ≤ r) (d : ℕ) :
    mass (2^d) (fun x => ¬ Meets C z x) ≤ 2*(2:ℝ)^d*r := by
  induction d with
  | zero =>
    rw [mass_zero]
    · positivity
    intro x hx hm
    rw [pow_zero] at hx
    exact hm (small (by omega))
  | succ d ih =>
    have hu := mass_mono (P:=fun x => ¬ Meets C z (2*x))
      (Q:=fun x => ¬ Meets C z x) (le_refl (2^d))
      (fun _ _ hm ht => hm (even hc ht))
    have he : mass (2^(d+1)) (fun x => ¬ Meets C z x) =
        mass (2^d) (fun x => ¬ Meets C z (2*x)) +
        mass (2^d) (fun x => ¬ Meets C z (2*x+1)) := by
      rw [pow_succ',mass_eq,mass_eq,mass_eq,sum_even_odd]
    rw [he,pow_succ]
    linarith only [hu,ih,odd_mass hc hr h d]

theorem all_mass (hc : Density.benchmark < C) (hr : 0 ≤ r)
    (h : ∀ N : ℕ, fail C z N ≤ r) (N : ℕ) :
    mass (N+1) (fun x => ¬ Meets C z x) ≤ 4*N*r := by
  by_cases hn : N = 0
  · rw [mass_zero]
    · positivity
    intro x hx hm
    exact hm (small (by omega))
  let d := Nat.log 2 N
  have hu : N+1 ≤ 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl : (2:ℝ)^d ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hn
  refine (mass_mono hu (fun _ _ h => h)).trans ((dyadic hc hr h _).trans ?_)
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hl hr]

theorem ordinary_tail (hc : Density.benchmark < C) (h : OddTail C) (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z N : ℕ,
      mass (N+1) (fun x => ¬ Meets C z x) ≤ K*N / (z+1:ℝ)^A := by
  obtain ⟨K,hK,hu⟩ := h A
  refine ⟨4*K,by positivity,fun z N => (all_mass hc (by positivity) (hu z) N).trans ?_⟩
  exact le_of_eq (by ring)

/-- Smallest dyadic threshold visited in the indicated time window. -/
def level (C : ℝ) (x : ℕ) :=
  if h : ∃ z, Meets C z x then Nat.find h else 0

theorem level_le (h : Meets C z x) : level C x ≤ z := by
  rw [level,dif_pos (show ∃ z, Meets C z x from ⟨_,h⟩)]
  exact Nat.find_min' _ h

theorem level_spec (hc : Density.benchmark < C) (x : ℕ) : Meets C (level C x) x := by
  by_cases hx : x ≤ 1
  · exact small hx
  have hc' := benchmark_pos.trans hc
  have h₁ : 1 ≤ C := by
    have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [slack hc,mul_le_mul_of_nonneg_left h₂ hc'.le]
  have h₂ := log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ x by exact_mod_cast (show 2 ≤ x by omega))
  have h₃ : 2 ≤ C*log x := (slack hc).trans (mul_le_mul_of_nonneg_left h₂ hc'.le)
  let t := ⌈log x/20⌉₊
  have h₄ : (t:ℝ) ≤ C*log x := by
    have h₅ := Nat.ceil_lt_add_one (div_nonneg (log_nat_nonneg x) (by norm_num : (0:ℝ)≤20))
    unfold t
    linarith only [h₅,h₃,mul_le_mul_of_nonneg_right h₁ (log_nat_nonneg x)]
  have h : ∃ z, Meets C z x :=
    ⟨_,t,Nat.le_ceil _,h₄,Nat.lt_two_pow_self.le⟩
  rw [level,dif_pos h]
  exact Nat.find_spec h

#print axioms ordinary_tail
#print axioms level_spec

end Bounds.Resample
