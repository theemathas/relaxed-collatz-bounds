import Bounds.Subquadratic
import Mathlib.Data.Nat.Sqrt

/-! Transfer a geometric sampling estimate to a bound in terms of
the starting bit length. All parameters are integers. -/
namespace Bounds
open RelaxedCollatz

/-- The arithmetic input, with the powers controlling the number,
height and range of the sparse terms spelled out separately. -/
def SampleEstimate (s m D : ℕ) : Prop :=
  ∀ {J K L x y a b : ℕ}, m ≤ L → J ≤ 2^(L/s) → K ≤ 2^(L/s) →
    2^L ≤ x → x ≤ 2^(L+1) →
    SparseEq J K L x y a b → s*b ≤ D*(m+J+1)*L

namespace Saving

variable {s m D c J L x y K : ℕ}

def floorSize (s m c : ℕ) := s*(c*(m+1))

theorem size_lower (hs : 0 < s) (hc : 0 < c) :
    m ≤ floorSize s m c :=
  (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hc).trans (Nat.le_mul_of_pos_left _ hs))

theorem exp_room (hs : 0 < s) (h : floorSize s m c ≤ L) :
    c*(m+1) ≤ L/s :=
  (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; exact h)

theorem count_bound (hm : 0 < m) (hj : J ≤ c*(m+1)) :
    2 * D * (m+J+1) * L ≤ (4*D*(c+1)) * (m*L) := by
  have h : m+J+1 ≤ (c+1)*(2*m) := by
    have h' := Nat.mul_le_mul_left c (show m+1 ≤ 2*m by omega)
    rw [Nat.add_mul]
    omega
  calc
    _ ≤ 2 * D * ((c+1)*(2*m)) * L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

theorem single (hs : 0 < s) (hm : 0 < m) (hc : 0 < c)
    (hj : J ≤ c*(m+1)) (prof : Sparse.Profile m J (c*(m+1)))
    (est : SampleEstimate s m D) (hx : 0 < x)
    (h : floorSize s m c ≤ Nat.log 2 x) :
    s*tau x ≤ 2*(Nat.log 2 x)^2 ∨
    ∃ y, 0 < y ∧ m + Nat.log 2 y ≤ Nat.log 2 x ∧
      s*tau x ≤ (4*D*(c+1))*(m*Nat.log 2 x) + s*tau y := by
  let L := Nat.log 2 x
  have hmL := (size_lower hs hc).trans h
  rcases prof L x hx le_rfl with ⟨a,b,p,hp⟩ | ⟨y,a,b,p,hg,hab,_,_,_,exp⟩
  · left
    apply (Nat.mul_le_mul_left s ((tau_le hx (runs_steps p hx)).trans hp)).trans
    rw [← Nat.mul_assoc]
    change floorSize s m c * (L+1) ≤ 2*L^2
    calc
      _ ≤ L*(2*L) := Nat.mul_le_mul h (show L+1 ≤ 2*L by omega)
      _ = _ := by ring
  right
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (exp_room hs h)
  have lj := (hj.trans Nat.lt_two_pow_self.le).trans hpow
  have eq := exp.sparseEq (by positivity)
    (Nat.mul_le_mul_right (L+1) Nat.lt_two_pow_self.le)
  have hb := est hmL lj hpow (Nat.pow_log_le_self _ hx.ne')
    (Nat.lt_pow_succ_log_self (by decide) x).le eq
  have hy : 0 < y := Within.pos (n:=a+b) ⟨_,_,p,le_rfl⟩ hx
  refine ⟨y,hy,log_drop hy hg,?_⟩
  apply (Nat.mul_le_mul_left s (tau_path hx p)).trans
  rw [Nat.mul_add]
  apply Nat.add_le_add_right
  calc
    _ ≤ 2*(s*b) := by rw [Nat.mul_add]; have := Nat.mul_le_mul_left s hab; omega
    _ ≤ 2*(D*(m+J+1)*L) := Nat.mul_le_mul_left 2 hb
    _ = 2*D*(m+J+1)*L := by ring
    _ ≤ _ := count_bound hm hj

theorem telescope {L' : ℕ} (hl : m+L' ≤ L) :
    m*L + (L')^2 ≤ L^2 := by
  have hh := Nat.mul_le_mul_right L hl
  rw [Nat.add_mul] at hh
  rw [sq,sq]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left L' (by omega : L' ≤ L)) _).trans hh

/-- Induct on bit length to avoid any dependence on the endpoint of
the last exceptional block. This also applies to other cost functions. -/
theorem total (f : ℕ → ℕ) (N : ℕ) (hm : 0 < m)
    (hq : ∀ x, 0 < x → f x ≤ K*(Nat.log 2 x)^2)
    (step : ∀ x, 0 < x → N ≤ Nat.log 2 x →
      s*f x ≤ 2*(Nat.log 2 x)^2 ∨
      ∃ y, 0 < y ∧ m + Nat.log 2 y ≤ Nat.log 2 x ∧
        s*f x ≤ D*(m*Nat.log 2 x) + s*f y)
    (hx : 0 < x) :
    s*f x ≤ (D+2)*(Nat.log 2 x)^2 + s*(K*N^2) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases small : Nat.log 2 x < N
    · have hh := Nat.mul_le_mul_left s ((hq x hx).trans
        (Nat.mul_le_mul_left K (Nat.pow_le_pow_left small.le 2)))
      exact hh.trans (Nat.le_add_left ..)
    rcases step x hx (by omega) with e|⟨y,hy,hl,he⟩
    · exact e.trans ((Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans (Nat.le_add_right ..))
    have hyx : y < x := by
      by_contra! h
      have := Nat.log_mono_right (b:=2) h
      omega
    have h1 := ih y hyx hy
    apply he.trans
    apply (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right D 2)) h1).trans
    rw [← Nat.add_assoc, ← Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (telescope hl)) _


theorem absorb {N A z : ℕ} (h : s * z ≤ A*L^2 + s*(K*N^2))
    (hs : 0 < s) (hl : s*N ≤ L) :
    s*z ≤ (A+K)*L^2 := by
  rw [Nat.add_mul]
  apply h.trans
  apply Nat.add_le_add_left
  calc
    _ = K * ((s*N)*N) := by ring
    _ ≤ K * (L*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hl
      ((Nat.le_mul_of_pos_left _ hs).trans hl))
    _ = _ := by rw [sq]

theorem enough_room {U : ℕ} (hs : 0 < s) (hc : c ≤ s)
    (hl : 2^((U+4)*s^2) ≤ L) :
    s*floorSize s (2^(U*s^2)) c ≤ L := by
  have h : s ≤ 2^s := Nat.lt_two_pow_self.le
  let m := 2^(U*s^2)
  calc
    _ ≤ 2^s*(2^s*(2^s*(m+m))) :=
      Nat.mul_le_mul h (Nat.mul_le_mul h (Nat.mul_le_mul (hc.trans h)
        (Nat.add_le_add_left (show 1 ≤ m from Nat.succ_le_of_lt (by unfold m; positivity)) _)))
    _ = 2^(s+(s+(s+(1+U*s^2)))) := by
      unfold m
      simp only [pow_add,pow_one,two_mul]
    _ ≤ 2^((U+4)*s^2) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.add_mul]
      have : s ≤ s^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hs
      omega
    _ ≤ _ := hl

/-- Turn the estimate for a free parameter into an inequality with
only the bit length visible, including all small inputs. -/
theorem optimize {A S U : ℕ} (f : ℕ → ℕ) (hu : 0 < U)
    (hq : ∀ x, 0 < x → f x ≤ K*(Nat.log 2 x)^2)
    (h : ∀ s, S ≤ s → 0 < s → ∀ x, 0 < x → 2^(U*s^2) ≤ Nat.log 2 x →
      s*f x ≤ A*(Nat.log 2 x)^2) :
    ∃ C : ℕ, ∀ x, 0 < x →
      Nat.log 2 (Nat.log 2 x) * (f x)^2 ≤ C * (Nat.log 2 x)^4 := by
  let D := (S+1)*K + 2*A
  refine ⟨U*D^2,?_⟩
  intro x hx
  let L := Nat.log 2 x
  let R := Nat.log 2 L
  let s := Nat.sqrt (R/U)
  have hR : R ≤ (s+1)^2*U := (Nat.lt_mul_of_div_lt (Nat.lt_succ_sqrt' _) hu).le
  have h₁ : (s+1)*f x ≤ D*L^2 := by
    by_cases hl : L = 0
    · have h := hq x hx
      change f x ≤ K*L^2 at h
      simp only [hl,zero_pow (by decide : 2 ≠ 0),mul_zero,nonpos_iff_eq_zero] at h
      simp [h]
    by_cases hs : s ≤ S
    · apply (Nat.mul_le_mul (Nat.succ_le_succ hs) (hq x hx)).trans
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    have h₂ : U*s^2 ≤ R := by
      rw [mul_comm]
      exact Nat.mul_le_of_le_div _ _ _ (Nat.sqrt_le' _)
    have h₃ := h s (by omega) (by omega) x hx (Nat.pow_le_of_le_log hl h₂)
    calc
      _ ≤ (2*s)*f x := Nat.mul_le_mul_right _ (by omega)
      _ = 2*(s*f x) := mul_assoc ..
      _ ≤ 2*(A*L^2) := Nat.mul_le_mul_left 2 h₃
      _ = (2*A)*L^2 := (mul_assoc ..).symm
      _ ≤ D*L^2 := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  calc
    _ ≤ (s+1)^2*U*(f x)^2 := Nat.mul_le_mul_right _ hR
    _ = U*((s+1)*f x)^2 := by ring
    _ ≤ U*(D*L^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2)
    _ = (U*D^2)*L^4 := by ring


theorem tau_base : ∃ K : ℕ, ∀ x, 0 < x → tau x ≤ K*(Nat.log 2 x)^2 := by
  obtain ⟨K,hK⟩ := quadratic_of_rules localRule loopRule replaceRule
  refine ⟨K,?_⟩
  intro x hx
  by_cases h : x = 1
  · subst x
    exact (tau_le (by decide) (n:=0) rfl).trans (Nat.zero_le _)
  obtain ⟨a,b,p,hp⟩ := hK x (by omega)
  exact (tau_le hx (runs_steps p hx)).trans hp

theorem transfer {S U : ℕ} (pf : Sparse.Profiles)
    (arith : ∀ s, S ≤ s → SampleEstimate s (2^(U*s^2)) D) :
    ∃ C : ℕ, ∀ x, 0 < x →
      Nat.log 2 (Nat.log 2 x) * (tau x)^2 ≤ C * (Nat.log 2 x)^4 := by
  obtain ⟨K,hK⟩ := tau_base
  obtain ⟨c,hc,prof⟩ := pf
  apply optimize (S:=S+c) (U:=U+4) (A:=4*D*(c+1)+2+K) tau (by omega) hK
  intro s hs ps x hx hl
  let m := 2^(U*s^2)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨J,_,hj,p⟩ := prof m
  have step := fun (x : ℕ) (hx : 0 < x) =>
    single ps hm hc hj p (arith s (by omega)) hx
  exact absorb (total tau _ hm hK step hx) ps
    (enough_room ps (by omega) hl)

end Saving
end Bounds
