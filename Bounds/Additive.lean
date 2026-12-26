import Bounds.Offset
import Bounds.Safety
import Bounds.Lower

/-! A decreasing test recovers optimal total cost up to an absolute
additive constant. Everything is stated directly in integer coordinates. -/

namespace Bounds
open RelaxedCollatz

/-- For a fixed halving budget the largest ratio is attained. No bound
on the number of U operations is imposed. -/
theorem best_exists (n H : ℕ) :
    ∃ a b y, Runs n a b y ∧ b ≤ H ∧ Offset.Ceiling n H (ratio a b) := by
  classical
  induction H with
  | zero =>
    refine ⟨0,0,n,.nil _,le_rfl,?_⟩
    intro i j z _ hj
    have : j = 0 := by omega
    subst j
    rw [ratio,ratio,pow_zero,pow_zero,div_one]
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  | succ H ih =>
    obtain ⟨a,b,y,p,hb,hc⟩ := ih
    by_cases h : ∃ i, ∃ z, Runs n i (H+1) z
    · let i := Nat.find h
      obtain ⟨z,r⟩ := Nat.find_spec h
      have hu : ∀ j w, Runs n j (H+1) w → ratio j (H+1) ≤ ratio i (H+1) := by
        intro j w s
        have hle : i ≤ j := Nat.find_min' h ⟨w,s⟩
        unfold ratio
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hle)
      rcases le_total (ratio a b) (ratio i (H+1)) with hl|hl
      · refine ⟨i,H+1,z,r,le_rfl,?_⟩
        intro A B Z s hB
        rcases Nat.eq_or_lt_of_le hB with rfl|hh
        · exact hu A Z s
        · exact (hc A B Z s (by omega)).trans hl
      · refine ⟨a,b,y,p,by omega,?_⟩
        intro A B Z s hB
        rcases Nat.eq_or_lt_of_le hB with rfl|hh
        · exact (hu A Z s).trans hl
        · exact hc A B Z s (by omega)
    · refine ⟨a,b,y,p,by omega,?_⟩
      intro A B Z s hB
      rcases Nat.eq_or_lt_of_le hB with rfl|hh
      · exact absurd ⟨A,Z,s⟩ h
      · exact hc A B Z s (by omega)

def B (n q : ℕ) := Nat.clog 2 (2*3^q*n)

theorem B_lower (n q : ℕ) : 2*3^q*n ≤ 2^(B n q) :=
  Nat.le_pow_clog (by decide) _

theorem B_upper {n : ℕ} (hn : 0 < n) (q : ℕ) : 2^(B n q) ≤ 4*3^q*n := by
  have h : 1 < 2*3^q*n := by
    have hp : 0 < 3^q*n := by positivity
    rw [Nat.mul_assoc]
    omega
  have hs : 0 < B n q := Nat.clog_pos (by decide) h
  have ht : 2^(B n q-1) < 2*3^q*n := Nat.pow_pred_clog_lt_self (by decide) h
  rw [show B n q = (B n q-1)+1 by omega,pow_succ']
  rw [Nat.mul_assoc] at ht ⊢
  omega

def Fails (n q : ℕ) := ¬ Safe q (2^(B n q)-3^q*n)

theorem fails_iff {n : ℕ} (hn : 0 < n) (q : ℕ) :
    Fails n q ↔ 2^(B n q) ≤ G n q := by
  rw [Fails,safe_iff hn,not_lt]

/-- Five UDD loops suffice to force failure, whatever the phase. -/
theorem padded_fails {n a b : ℕ} (hn : 0 < n) (p : Runs n a b 1) :
    Fails n (a+5) := by
  apply (fails_iff hn _).mpr
  have h := (product_bounds p hn).1
  rw [Nat.mul_one] at h
  have hg := le_G hn (p.append (pad_one 5))
  apply (B_upper hn _).trans
  apply le_trans _ hg
  rw [pow_add,pow_add,Nat.mul_one]
  norm_num
  linarith [Nat.zero_le (3^a*n)]

theorem failure_exists {n : ℕ} (hn : 0 < n) : ∃ q, Fails n q := by
  obtain ⟨a,b,p,_⟩ := steps_runs (tau_attained hn)
  exact ⟨a+5,padded_fails hn p⟩

open scoped Classical

/-- First failure of the test on a positive integer. -/
noncomputable def Q (n : ℕ) := if h : 0 < n then Nat.find (failure_exists h) else 0

theorem Q_fails {n : ℕ} (hn : 0 < n) : Fails n (Q n) := by
  rw [Q,dif_pos hn]
  exact Nat.find_spec (failure_exists hn)

theorem Q_bound {n : ℕ} (hn : 0 < n) : Q n + B n (Q n) ≤ tau n + 14 := by
  obtain ⟨a,b,p,he⟩ := steps_runs (tau_attained hn)
  have hu : Q n ≤ a+5 := by
    rw [Q,dif_pos hn]
    exact Nat.find_min' (failure_exists hn) (padded_fails hn p)
  have hl := (product_bounds p hn).1
  rw [Nat.mul_one] at hl
  have hb : B n (Q n) ≤ b+9 := by
    apply Nat.clog_le_of_le_pow
    have ht := Nat.pow_le_pow_right (by decide : 0<3) hu
    apply (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 ht)).trans
    rw [pow_add,pow_add]
    linarith [Nat.zero_le (3^a*n)]
  omega

def OffsetControl (K : ℕ) := ∀ (n H : ℕ) (M : ℚ), 0 < n →
  Offset.Ceiling n H M →
  ∀ a b y, Runs n a b y → b ≤ H → ratio a b*y - n ≤ K*M

theorem failure_progress {K n q : ℕ} {M : ℚ}
    (hc : OffsetControl K) (hn : 0 < n) (h : Fails n q)
    (hm : Offset.Ceiling n (B n q) M) : (n:ℚ) ≤ (K+1)*M := by
  obtain ⟨b,y,p,he⟩ := G_attained hn q
  have hg := (fails_iff hn q).mp h
  rw [he] at hg
  have hM := hm.pos
  by_cases hb : b ≤ B n q
  · have ht := (B_lower n q).trans hg
    have hq : (2:ℚ)*3^q*n ≤ 2^b*y := by exact_mod_cast ht
    have hy : (2:ℚ)*n ≤ ratio q b*y := by
      rw [ratio,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
    linarith [hc _ _ _ hn hm _ _ _ p hb]
  · obtain ⟨i,j,z,s,_,hi⟩ := split_down p (by omega : B n q ≤ b)
    have hr := hm _ _ _ s le_rfl
    have hq : (2:ℚ)*3^q*n ≤ 2^(B n q) := by exact_mod_cast B_lower n q
    have hpow : (3:ℚ)^i ≤ 3^q := pow_le_pow_right₀ (by norm_num) (by omega)
    have hu : (2:ℚ)*n ≤ ratio i (B n q) := by
      rw [ratio,le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (α:=ℚ) n)]
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) K) hM.le]

theorem short_failure {K n q : ℕ}
    (hc : OffsetControl K) (hn : 0 < n) (h : Fails n q) :
    ∃ a b y, Runs n a b y ∧ a ≤ q + 4*(K+1) ∧ b ≤ B n q ∧ y ≤ 2*K+1 := by
  obtain ⟨a,b,y,p,hb,hm⟩ := best_exists n (B n q)
  have hr := failure_progress hc hn h hm
  have ho := hc _ _ _ hn hm _ _ _ p hb
  refine ⟨a,b,y,p,?_,hb,?_⟩
  · rw [ratio,← mul_div_assoc,le_div_iff₀ (by positivity)] at hr
    have hg : n * 3^a ≤ (K+1)*2^b := by exact_mod_cast hr
    have ht := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans (B_upper hn q)
    have hs : 4*(K+1) ≤ 3^(4*(K+1)) :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) _)
    apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n*3^a ≤ (K+1)*(4*3^q*n) := hg.trans (Nat.mul_le_mul_left _ ht)
      _ = n*(3^q*(4*(K+1))) := by ring
      _ ≤ n*(3^q*3^(4*(K+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
      _ = n*3^(q+4*(K+1)) := by rw [pow_add]
  · have hy : (y:ℚ) ≤ 2*K+1 := by
      apply le_of_mul_le_mul_left _ hm.pos
      linarith
    exact_mod_cast hy

/-- Integer-coordinate version of the additive estimate. Since
B(n,q) is the ceiling of 1 + log₂ n + q log₂ 3, this recovers τ from
the first failure Q up to an absolute additive constant. -/
theorem tau_from_Q : ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    Q n + B n (Q n) ≤ tau n + 14 ∧ tau n ≤ Q n + B n (Q n) + C := by
  obtain ⟨K,hK⟩ := offset_bound
  obtain ⟨S,hS⟩ := small_bound (2*K+1)
  refine ⟨4*(K+1)+S,?_⟩
  intro n hn
  refine ⟨Q_bound hn,?_⟩
  obtain ⟨a,b,y,p,ha,hb,hy⟩ := short_failure hK hn (Q_fails hn)
  have h := Within.pos (x:=n) (y:=y) (n:=a+b) ⟨_,_,p,le_rfl⟩ hn
  obtain ⟨i,j,r,hs⟩ := hS y h hy
  exact (tau_le hn (runs_steps (p.append r) hn)).trans (by omega)

end Bounds
