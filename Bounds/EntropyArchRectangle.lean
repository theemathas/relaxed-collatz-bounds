import Bounds.EntropyArchPropagate
import Bounds.EntropyPadicZero

/-! Construct a rectangular family of integral moments for two powers.
Weighted Taylor extrapolation and the rectangular zero estimate give
incompatible bounds if the two powers are sufficiently close. -/

noncomputable section
namespace Bounds.Entropy.Arch
open Finset Padic

variable {a b L M I v : ℕ} {u : ℝ}

private lemma inj (h : a.Coprime b) (hb : I ≤ b) :
    Function.Injective (stride (I:=I) (J:=I) a b) := by
  have hj {p q : Fin I × Fin I} (hpq : stride a b p = stride a b q) :
      q.2.val ≤ p.2.val := by
    by_contra! hlt
    unfold stride at hpq
    have hd : b ∣ a*(q.2.val-p.2.val) := by
      rw [Nat.mul_sub]
      have hh : a*q.2.val-a*p.2.val = b*p.1.val-b*q.1.val := by omega
      rw [hh,← Nat.mul_sub]
      exact dvd_mul_right _ _
    have he := h.symm.dvd_of_dvd_mul_left hd
    have := Nat.le_of_dvd (by omega) he
    omega
  intro p q hpq
  have he := le_antisymm (hj hpq.symm) (hj hpq)
  unfold stride at hpq
  rw [he,add_left_inj] at hpq
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) hpq)) (Fin.ext he)

private def values (p : Fin I × Fin I) : ℤ := 2^p.1.val * 3^p.2.val

private lemma value_size (p : Fin I × Fin I) : (values p).natAbs ≤ 2^(3*I) := by
  rw [values,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
    show (2:ℤ).natAbs=2 by decide,show (3:ℤ).natAbs=3 by decide]
  have h : 3^p.2.val ≤ (2:ℕ)^(2*p.2.val) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma value_error (h : Grid u b M) (hv : 2 ≤ v)
    (hd : |(2:ℝ)^a - 3^b| * 2^v ≤ 3^b) (m : ℕ) (hm : m < M)
    (p : Fin I × Fin I) :
    |(u^m)^(stride a b p) - (values p:ℝ)^m| * 2^v ≤ 2^(6*M*I) := by
  have hu := h.pos
  have hb := h.positive
  have ht : |u^a-3| * 2^v ≤ 3 := by
    refine close_root (n := b) (by positivity) (by norm_num) (by exact_mod_cast hb)
      (by positivity) ?_
    rw [←pow_mul,Nat.mul_comm,pow_mul,h.hu₂]
    exact hd
  have hq : u^a ≤ 4 := by
    have h₂ : (4:ℝ) ≤ 2^v :=
      (show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hv)
    linarith only [ht,le_abs_self (u^a-3),mul_le_mul_of_nonneg_left h₂ (abs_nonneg (u^a-3))]
  have he : (u^m)^(stride a b p) = (2:ℝ)^(p.1.val*m)*(u^a)^(p.2.val*m) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,stride,pow_add,pow_mul u b,pow_mul u a,h.hu₂,
      mul_pow,←pow_mul,←pow_mul (u^a)]
  have he' : (values p:ℝ)^m = (2:ℝ)^(p.1.val*m)*3^(p.2.val*m) := by
    simp [values,mul_pow,pow_mul]
  rw [he,he',←mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(p.1.val*m)),mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (close_power (by positivity) hq (by positivity) ht _) (by positivity)).trans ?_
  rw [←pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h₀ : 1 ≤ M*I := Nat.mul_pos (by omega) (Nat.zero_lt_of_lt p.1.isLt)
  nlinarith only [h₀,Nat.mul_le_mul hm.le p.1.isLt.le,Nat.mul_le_mul hm.le p.2.isLt.le]


theorem rectangle (h : a.Coprime b) (ha : a ≤ 2*b) (hb : b ≤ 2^L)
    (hm : M = 512*(L+1)) (hi : I = 2048*M) (hib : I ≤ b)
    (hv : 50*M*(8192*I) ≤ v) (hd : |(2:ℝ)^a - 3^b| * 2^v ≤ 3^b) : False := by
  have hm' : 512 ≤ M := by omega
  have hi' : 0 < I := by omega
  have hb' : 0 < b := by omega
  have hv' : 2 ≤ v := by
    have h₀ : 1 ≤ M*I := Nat.mul_pos (by omega) hi'
    nlinarith only [h₀,hv]
  let u := (2:ℝ) ^ (b:ℝ)⁻¹
  have hu : Grid u b M :=
    ⟨by omega,by omega,Real.one_le_rpow (by norm_num) (by positivity),
      Real.rpow_inv_natCast_pow (by norm_num) hb'.ne'⟩
  have hcard : Fintype.card (Fin I × Fin I) ≤ 2^(2*I) := by
    rw [Fintype.card_prod,Fintype.card_fin,two_mul,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  have hn (p : Fin I × Fin I) : stride a b p ≤ 3*b*I := by
    unfold stride
    nlinarith only [Nat.mul_le_mul_left b p.1.isLt.le,Nat.mul_le_mul ha p.2.isLt.le]
  have hn' (p : Fin I × Fin I) : stride a b p ≤ I*2^(L+2) := by
    rw [pow_add]
    nlinarith only [hn p,Nat.mul_le_mul_left I hb]
  have hsize : 2*I+(I+8*M*I+(L+2+1)*(256*I)+3*I*M) ≤ 16*M*I := by
    nlinarith only [Nat.mul_le_mul_right I hm',congrArg (fun x => x*I) hm]
  have hbox : (16*M*I+2)*(M*(256*I)) < (8*M*I)*Fintype.card (Fin I × Fin I) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    have hmi : 1 ≤ M*I := Nat.mul_pos (by omega) hi'
    nlinarith only [hmi,Nat.mul_le_mul_right (M*I) hmi,
      congrArg (fun x => x * (M*I*I)) hi]
  obtain ⟨c,hc,hs,hzero⟩ := small_moments hcard hn' value_size hsize hbox
  have grow : ∀ S ≤ 8192*I, ∀ m < M, ∀ s < S, form c (stride a b) values m s = 0 := by
    intro S hS
    induction S with
    | zero => simp
    | succ S ih =>
      by_cases hs' : S < 256*I
      · exact fun m hm s h => hzero m hm s (by omega)
      have hprev := ih (by omega)
      intro m hmm s hss
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hss) with h|rfl
      · exact hprev m hmm s h
      exact propagate hu (by omega) hb hi' (by omega) (by omega) hv hcard hs hn
        (value_error hu hv' hd) hprev hmm
  apply weighted_zero hb' (inj h hib) (fun m => 2^m)
    (fun m j => (3^j.val)^m)
    (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective
    (fun _ => by positivity) (fun _ _ => by positivity) _ hc _ (grow _ le_rfl)
  · intro m p
    unfold values
    push_cast
    rw [mul_pow,←pow_mul,←pow_mul (2:ℚ) m,Nat.mul_comm p.1.val]
  · rw [Nat.mul_sub]
    have : I + I*I + M*I ≤ M*(8192*I) := by
      nlinarith only [Nat.mul_le_mul_right I hm',congrArg (fun x => x*I) hi]
    omega

end Bounds.Entropy.Arch
