import Bounds.LadderTaoFourier

/-!
# Fourier bound after deleting low-frequency factors

Carrying extra trits at the end of the coefficient causes no loss.
The same envelope lemma applies after reindexing the frequency.
-/

noncomputable section
namespace Bounds.Tao
open Finset

variable {r d b : ℕ} {a k : ℤ}

theorem cancel_four (h : (3:ℤ)^d ∣ 4*a) : (3:ℤ)^d ∣ a := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_mul] at h
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact ((show Nat.Coprime (3:ℤ).natAbs (4:ℤ).natAbs by decide).pow_left d).dvd_of_dvd_mul_left h

theorem muted_down (h : Muted (d+r) ((3:ℤ)^d*k)) : Muted r k := by
  obtain ⟨z,hz,hb⟩ := h
  rw [pow_add] at hz hb
  have hd := hz.of_dvd (dvd_mul_right ..)
  obtain ⟨a,ha⟩ := cancel_four (hd.dvd_iff.mpr (dvd_mul_right ..))
  rw [ha,mul_left_comm] at hz
  rw [ha,abs_mul,abs_of_pos (show (0:ℤ) < 3^d by positivity),mul_left_comm] at hb
  exact ⟨a,Int.ModEq.mul_left_cancel' (by positivity) hz,
    le_of_mul_le_mul_left hb (by positivity)⟩

def lifted (F : ℕ → ℤ → ℝ) (d r : ℕ) (k : ℤ) : ℝ :=
  if r ≤ 1 then 1 else F (d+r) (3^d*k)

theorem lifted_le {F} (h : Envelope F) (d r : ℕ) (k : ℤ) :
    F (d+r) (3^d*k) ≤ lifted F d r k := by
  unfold lifted
  split
  · exact (h.range ..).2
  exact le_rfl

theorem lifted_envelope {F} (h : Envelope F) (d : ℕ) : Envelope (lifted F d) := by
  constructor
  · intro r k
    unfold lifted
    split
    · exact ⟨zero_le_one,le_rfl⟩
    exact h.range ..
  · intro r hr k; exact if_pos hr
  · intro r k l he
    have he' : 3^d*k ≡ 3^d*l [ZMOD 3^(d+r)] := by rw [pow_add];exact he.mul_left'
    simp only [lifted,h.periodic he']
  intro r k a hr ha
  have ha' : 4*(3^d*a) ≡ 3^d*k [ZMOD 3^(d+r)] := by
    rw [pow_add,mul_left_comm]
    exact ha.mul_left'
  have hc : charge (d+r) (3^d*k) ≤ charge r k := by
    unfold charge
    split
    next hh => rw [if_pos (muted_down hh)]
    split <;> norm_num [atten]
  rw [lifted,if_neg (by omega)]
  apply (h.step (by omega) ha').trans
  rw [show d+r-1=d+(r-1) by omega,show d+r-2=d+(r-2) by omega]
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add (lifted_le h ..)
    (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) (lifted_le h ..)
      (h.range ..).1 (mul_nonneg (by norm_num) (charge_bound ..).1))) (lifted_le h ..))
      (by norm_num)

def Raw (A : ℕ) (C : ℝ) : Prop :=
  ∀ (b r d : ℕ) (k : ℤ), d ≤ r → ¬ 3^d ∣ k →
    ((r:ℝ)-(d:ℝ))^A * ‖∑ w ∈ words b r, χ r (k*value w)‖ ≤ C*2^b

theorem strip (h : ¬ 3^d ∣ k) : ∃ t < d, ∃ a : ℤ, k=3^t*a ∧ ¬3 ∣ a := by
  induction d generalizing k with
  | zero => simp at h
  | succ d ih =>
    by_cases hk : 3 ∣ k
    · obtain ⟨a,rfl⟩ := hk
      rw [pow_succ',mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)] at h
      obtain ⟨t,ht,a,rfl,ha⟩ := ih h
      exact ⟨t+1,by omega,a,by rw [pow_succ',mul_assoc],ha⟩
    exact ⟨0,by omega,k,by simp,hk⟩

theorem high (A : ℕ) : ∃ C : ℝ, 0 < C ∧ Raw A C := by
  obtain ⟨C,hC,h⟩ := envelope_bound A
  refine ⟨C,hC,?_⟩
  intro b r d k hd hk
  obtain ⟨t,ht,a,rfl,ha⟩ := strip hk
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (ht.le.trans hd)
  have hp : ¬ (3:ℤ) ∣ 2^b*a := by
    induction b with
    | zero => simpa
    | succ b ih => rw [pow_succ',mul_assoc]; omega
  have hh := h _ (lifted_envelope (mass_envelope (b+1)) t) r _ hp
  have hb : ‖coeff b (t+r) (3^t*(2^b*a))‖ ≤ mass (b+1) (t+r) (3^t*(2^b*a)) :=
    single_le_sum (f:=fun j => ‖coeff j (t+r) (3^t*(2^b*a))‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr (by omega : b<b+1))
  have he : ((t+r:ℕ):ℝ)-d ≤ r+1 := by
    push_cast
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr ht.le]
  have hx := pow_le_pow_left₀ (sub_nonneg.mpr (Nat.cast_le.mpr hd)) he A
  have hu := (mul_le_mul hx ((hb.trans (mass_pad ..)).trans
    (lifted_le (mass_envelope _) ..)) (norm_nonneg _) (W_pos A r).le).trans hh
  rw [raw_eq,mul_left_comm ((2:ℤ)^b),norm_mul,norm_pow,Complex.norm_ofNat,
    mul_comm ((2:ℝ)^b),←mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

end Bounds.Tao
