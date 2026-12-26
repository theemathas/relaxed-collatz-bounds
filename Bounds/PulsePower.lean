import Bounds.LadderTaoPulse
import Mathlib.Data.Nat.Log

/-! Polynomial dependence of the smoothing horizon on a desired
reciprocal pulse bound. -/

noncomputable section
namespace Bounds.Tao.Pulses
open Filter
open scoped Topology

private theorem M (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    mix (n+1) f i = (mix n f i+mix n f (i+1))/2 := by rw [mix]

private theorem variance (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    (n+1:ℝ)*(mix n f i-mix n f (i+1))^2 ≤
    4*(mix (n+1) (fun j => (f j)^2) i-(mix (n+1) f i)^2) := by
  induction n generalizing i with
  | zero => simp only [mix,Nat.cast_zero]; exact le_of_eq (by ring)
  | succ n ih =>
    rw [M (n+1),M (n+1),Nat.cast_succ]
    have h₁ := ih i
    have h₂ := ih (i+1)
    simp only [M n f] at h₁ h₂ ⊢
    linarith only [h₁,h₂,mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
      (sq_nonneg (mix n f i-2*mix n f (i+1)+mix n f (i+2)))]

variable {q K d k : ℕ}

private lemma smooth (hq : 0 < q) (hK : 0 < K)
    (hd' : 4*q^2*K^4 ≤ d) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (h : ℕ) (hh : h ≤ K) :
    mix (2*d) f 0 ≤ mix (2*d) f h + 1/((q:ℝ)*K) := by
  let δ := 1/((q:ℝ)*K^2)
  have hd : 0 < δ := by unfold δ; positivity
  have hl : 4 ≤ (d:ℝ)*δ^2 := by
    have hr : 4*(q:ℝ)^2*K^4 ≤ d := by exact_mod_cast hd'
    unfold δ
    field_simp
    exact hr
  have one (i : ℕ) : mix (2*d) f i ≤ mix (2*d) f (i+1)+δ := by
    by_contra! h
    have hb : 4 < ((↑(2*d:ℕ):ℝ)+1)*δ^2 := by
      push_cast
      linarith only [hl,sq_nonneg δ]
    have h₁ : δ^2 ≤ (mix (2*d) f i - mix (2*d) f (i+1))^2 :=
      pow_le_pow_left₀ hd.le (by linarith only [h]) _
    have h₂ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (↑(2*d:ℕ):ℝ)+1)).trans
      (variance (2*d) f i)
    have h₃ : mix (2*d+1) (fun j => f j ^ 2) i ≤ 1 :=
      mix_bound (fun j => by simpa using pow_le_pow_left₀ (hf j).1 (hf j).2 2) _ _
    linarith only [h₂,h₃,hb,sq_nonneg (mix (2*d+1) f i)]
  have many (i : ℕ) : mix (2*d) f 0 ≤ mix (2*d) f i + i*δ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih,one i]
  exact (many h).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) hd.le).trans_eq
      (by unfold δ; field_simp)))

private lemma horizon (hq : 0 < q) (hk : k+1 ≤ K) (hK : 4^(k+2) ≤ K)
    (hd' : 4*q^2*K^4 ≤ d) (hρ : ρ^k ≤ 1/(2*(q:ℝ)))
    (w : Mask) (h : Pulses w) : mix (2*d) (march w (k+2) 0 0) 0 ≤ 1/(q:ℝ) := by
  have hr : 0 ≤ ρ := by norm_num [ρ,atten]
  have hr' : ρ < 1 := by norm_num [ρ,atten]
  have hK' : 0 < K := by omega
  let δ := 1/((q:ℝ)*K)
  have hd : 0 < δ := by unfold δ; positivity
  let G (l : ℕ) := mix (2*d) (march w l 0 0) 0
  have step (l : ℕ) (hl : l ≤ k) : G (l+2) ≤ ρ^l + l*δ/2 := by
    induction l with
    | zero =>
      simpa [G] using mix_bound (f:=march w 2 0 0) (c:=1)
        (fun i => (h.bound _ _ _ i).2) (2*d) 0
    | succ l ih =>
      obtain ⟨t,ht,h₁,h₂⟩ := h.shift (l+2) (by omega)
      have hh := smooth hq hK' hd' (march w (l+2+1) 0 0) (h.bound _ _ _) t
        (ht.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hK))
      have he : mix (2*d) (fun i => march w (l+2+1) 0 0 i +
          march w (l+2+1) 0 0 (i+t)) 0 ≤
          mix (2*d) (fun i => 2*ρ*march w (l+2) 0 0 i) 0 :=
        mix_mono fun i _ _ => h.pair h₁ h₂ _ _ _ _ (by omega)
      rw [mix_add,mix_shift,Nat.zero_add,mix_mul] at he
      unfold G at *
      change _ ≤ _ + δ at hh
      rw [Nat.cast_succ,pow_succ]
      linarith only [hh,he,mul_le_mul_of_nonneg_left (ih (by omega)) hr,
        mul_le_mul_of_nonneg_right hr'.le
          (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) hd.le)]
  have hq' : (k:ℝ)*δ ≤ 1/(q:ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show k ≤ K by omega)) hd.le).trans_eq
      (by unfold δ; field_simp)
  change G (k+2) ≤ _
  rw [show 1/(2*(q:ℝ)) = (1/q)/2 by ring] at hρ
  linarith only [step k le_rfl,hρ,hq']

theorem power :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ d : ℕ, q^B ≤ d →
      ∃ T : ℕ, 100*T+1 ≤ d ∧ ∀ w : Mask, Pulses w →
        mix (2*d) (march w T 0 0) 0 ≤ 1/(q:ℝ) := by
  have hr : 0 ≤ ρ := by norm_num [ρ,atten]
  have hr' : ρ < 1 := by norm_num [ρ,atten]
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  let H := 6*m+4
  refine ⟨3+H*4,by omega,?_⟩
  filter_upwards [eventually_ge_atTop 101] with q hq
  intro d hd
  let n := Nat.log 2 q
  let k := m*(n+2)
  let K := 4^(k+2)
  have hn : 1 ≤ n := Nat.log_pos (by decide) (by omega)
  have hq' : 0 < q := by omega
  have hK : K ≤ q^H := by
    unfold K
    rw [show 4 = 2^2 by decide,←pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hq'.ne') H)
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    change _ ≤ n*H
    unfold k H
    nlinarith
  have ht : k+2 ≤ K := by
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  have hp : 4*q^2*K^4 ≤ d := by
    apply le_trans _ hd
    rw [pow_add,pow_mul]
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hK _)
    rw [show (3:ℕ) = 2+1 by decide,pow_succ' q 2]
    exact Nat.mul_le_mul_right _ (by omega : 4 ≤ q)
  refine ⟨k+2,?_,horizon hq' (by omega : k+1 ≤ K) le_rfl hp ?_⟩
  · have hq'' : 101 ≤ 4*q^2 := by nlinarith
    have hh : K ≤ K^4 := le_self_pow₀ (by omega) (by decide)
    have := Nat.mul_le_mul hq'' hh
    omega
  unfold k
  rw [pow_mul]
  apply (pow_le_pow_left₀ (pow_nonneg hr m) hm.le (n+2)).trans
  rw [one_div,inv_pow,one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have he : 2*q ≤ 2^(n+2) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1<2) q).le
  exact_mod_cast he

#print axioms power

end Bounds.Tao.Pulses
