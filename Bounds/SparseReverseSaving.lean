import Bounds.SparseReverseCost
import Bounds.Rate

/-!
Transfer the forward sparse sampling estimate to reverse and all-pairs
lengths. The arithmetic lemma is applied at the smaller endpoint, whose
bit length differs from the larger endpoint's by at most R.
-/

namespace Bounds.Sparse.Reverse
open Saving RelaxedCollatz

variable {s m c D J y : ℕ}

theorem sample_step (hs : 0 < s) (hm : 0 < m) (hc : 0 < c)
    (hj : J ≤ c*(m+1)) (prof : Profile m J (c*(m+1)))
    (est : SampleEstimate s m D) (hy : 0 < y)
    (h : floorSize s m (3*c) ≤ Nat.log 2 y) :
    s*reverseTau y ≤ 2*(Nat.log 2 y)^2 ∨
    ∃ x, 0 < x ∧ m + Nat.log 2 x ≤ Nat.log 2 y ∧
      s*reverseTau y ≤ (4*D*(c+1)+1)*(m*Nat.log 2 y) + s*reverseTau x := by
  by_cases hu : y%3 ≠ 0
  case neg =>
    left
    simp [reverseTau,hu]
  let L := Nat.log 2 y
  let R := c*(m+1)
  have hr : m ≤ R := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hc)
  have h3 : s*(2*R) + s*R ≤ L := by
    rw [show s*(2*R)+s*R = floorSize s m (3*c) by unfold R floorSize; ring]
    exact h
  have hsR : s*R ≤ L := by omega
  have hR := Nat.le_mul_of_pos_left R hs
  have hRL : R ≤ L := hR.trans hsR
  rcases prof L y hu le_rfl with p | ⟨x,a,b,hx,p,hg,hxy,hab,_,exp⟩
  · left
    apply (Nat.mul_le_mul_left s (reverseTau_le p)).trans
    rw [← Nat.mul_assoc]
    calc
      _ ≤ L*(2*L) := Nat.mul_le_mul hsR (show L+1 ≤ 2*L by omega)
      _ = 2*L^2 := by ring
  right
  have hx' : 0 < x := by omega
  let X := Nat.log 2 x
  have hd : m + X ≤ L := log_drop hx' hg
  have hlow : L ≤ R+X := log_control hy hxy
  have hroom : 2*R ≤ X/s :=
    (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; omega)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hroom
  have hmX : m ≤ X := by
    have h := hroom.trans (Nat.div_le_self X s)
    omega
  have hJ : J ≤ 2^(X/s) := by
    exact (hj.trans (show R ≤ 2*R by omega)).trans (Nat.lt_two_pow_self.le.trans hpow)
  have eq := sparseEq hy hxy exp
  have hb := est hmX hJ hpow (Nat.pow_log_le_self _ hx'.ne')
    (Nat.lt_pow_succ_log_self (by decide) x).le eq
  refine ⟨x,hx',hd,?_⟩
  apply (Nat.mul_le_mul_left s (reverseTau_path hx p)).trans
  rw [Nat.mul_add]
  apply Nat.add_le_add_right
  have h1 : 2*(s*b) ≤ 4*D*(c+1)*(m*L) := by
    apply (Nat.mul_le_mul_left 2 hb).trans
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact (count_bound hm hj).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m (by omega : X ≤ L)))
  have h2 := Nat.mul_le_mul_left s hab
  rw [Nat.mul_add] at h2
  have h3' := hsR.trans (Nat.le_mul_of_pos_left _ hm)
  rw [Nat.mul_add,Nat.succ_mul]
  simp only [L,R] at h1 h3' ⊢
  omega

theorem transfer {S U : ℕ} (pf : Profiles)
    (arith : ∀ s, S ≤ s → SampleEstimate s (2^(U*s^2)) D) :
    ∃ C : ℕ, ∀ y, 0 < y →
      Nat.log 2 (Nat.log 2 y) * (reverseTau y)^2 ≤ C * (Nat.log 2 y)^4 := by
  obtain ⟨K,hK⟩ := reverseTau_base
  obtain ⟨c,hc,prof⟩ := pf
  apply optimize (S:=S+3*c) (U:=U+4) (A:=4*D*(c+1)+1+2+K) reverseTau (by omega) hK
  intro s hs ps y hy hl
  let m := 2^(U*s^2)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨J,_,hj,p⟩ := prof m
  have step := fun (y : ℕ) (hy : 0 < y) =>
    sample_step ps hm hc hj p (arith s (by omega)) hy
  exact absorb (total reverseTau _ hm hK step hy) ps
    (enough_room ps (by omega) hl)

end Bounds.Sparse.Reverse

namespace Bounds
open RelaxedCollatz

theorem reverseTau_saving :
    ∃ C : ℕ, ∀ y, 0 < y →
      Nat.log 2 (Nat.log 2 y) * (reverseTau y)^2 ≤ C * (Nat.log 2 y)^4 :=
  Sparse.Reverse.transfer reverseProfiles ladder_estimate

/-- Transfer from an individual bit length to any common upper bound L.
If log L is much larger than the old logarithm, the quadratic estimate
alone is enough since the old bit length then has square at most L. -/
theorem saving_mono {t n L K C : ℕ} (base : t ≤ K*n^2)
    (h : Nat.log 2 n * t^2 ≤ C*n^4) (hn : n ≤ L) :
    Nat.log 2 L * t^2 ≤ (2*C+2*K^2)*L^4 := by
  by_cases hs : Nat.log 2 L ≤ 2*Nat.log 2 n + 2
  · have hb : t^2 ≤ K^2*n^4 := by
      apply (Nat.pow_le_pow_left base 2).trans
      rw [mul_pow,← pow_mul]
    calc
      _ ≤ (2*Nat.log 2 n + 2)*t^2 := Nat.mul_le_mul_right _ hs
      _ = 2*(Nat.log 2 n*t^2)+2*t^2 := by ring
      _ ≤ 2*(C*n^4)+2*(K^2*n^4) := Nat.add_le_add (Nat.mul_le_mul_left _ h)
        (Nat.mul_le_mul_left _ hb)
      _ = (2*C+2*K^2)*n^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 4)
  · have hl := Nat.log_le_self 2 L
    have hL : 0 < L := by omega
    have hpow : n^2 ≤ L := by
      apply (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le 2).trans
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans (Nat.pow_log_le_self 2 hL.ne')
    calc
      _ ≤ L^2 * (K*L)^2 :=
        Nat.mul_le_mul (hl.trans (by rw [sq]; exact Nat.le_mul_of_pos_right _ hL))
          (Nat.pow_le_pow_left (base.trans (Nat.mul_le_mul_left K hpow)) 2)
      _ = K^2*L^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- The strengthened uniform bound, for every admissible pair and every
common upper bound on both floor logarithms. -/
theorem all_pairs_saving :
    ∃ C : ℕ, ∀ L x y : ℕ, 0 < x → y%3 ≠ 0 →
      Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
      ∃ a b : ℕ, Runs x a b y ∧ Nat.log 2 L * (a+b)^2 ≤ C*L^4 := by
  obtain ⟨A,f⟩ := tau_saving
  obtain ⟨B,g⟩ := reverseTau_saving
  obtain ⟨K,hK⟩ := Saving.tau_base
  obtain ⟨M,hM⟩ := reverseTau_base
  let D := 2*A+2*K^2
  let E := 2*B+2*M^2
  refine ⟨4*(D+E),?_⟩
  intro L x y hx hu h1 h2
  have hy : 0 < y := by omega
  have f' := saving_mono (hK x hx) (f x hx) h1
  have g' := saving_mono (hM y hy) (g y hy) h2
  obtain ⟨a,b,p,hp⟩ := pair_path hx hu
  have h : (a+b)^2 ≤ 4*((tau x)^2+(reverseTau y)^2) := by
    rcases le_total (tau x) (reverseTau y) with h|h
    · apply (Nat.pow_le_pow_left (by omega : a+b ≤ 2*reverseTau y) 2).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)
    · apply (Nat.pow_le_pow_left (by omega : a+b ≤ 2*tau x) 2).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  refine ⟨a,b,p,?_⟩
  calc
    _ ≤ Nat.log 2 L * (4*((tau x)^2+(reverseTau y)^2)) := Nat.mul_le_mul_left _ h
    _ = 4*(Nat.log 2 L*(tau x)^2 + Nat.log 2 L*(reverseTau y)^2) := by ring
    _ ≤ 4*(D*L^4 + E*L^4) := Nat.mul_le_mul_left 4 (Nat.add_le_add f' g')
    _ = _ := by ring

end Bounds
