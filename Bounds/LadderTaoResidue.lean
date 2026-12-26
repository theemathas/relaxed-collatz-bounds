import Bounds.LadderTaoPulse
import Mathlib.Data.Int.ModEq

/-!
# Shifts of the remaining ternary precision

For a nonzero integer u with 4 ∤ u, the j-th test inspects the small
residue of u times a power of three modulo 4^(j+1). Changing the number
of ones by 4^(j-1) preserves all previous tests and separates this one.
-/

noncomputable section
namespace Bounds.Tao
open scoped Classical

variable {u a b c : ℤ} {r j k : ℕ}

theorem shift_exact (hj : 2 ≤ j) :
    ∃ p : ℤ, (3:ℤ)^(4^(j-1)) = 1+4^j*p ∧ Odd p := by
  induction j,hj using Nat.le_induction with
  | base => exact ⟨5,by norm_num,by decide⟩
  | succ j hj ih =>
    obtain ⟨p,hp,ho⟩ := ih
    obtain ⟨a,ha⟩ := pow_dvd_pow (4:ℤ) hj
    let z := a*p
    let q := 1+24*z+256*z^2+1024*z^3
    refine ⟨p*q,?_,ho.mul ?_⟩
    · rw [show j+1-1=j-1+1 by omega,pow_succ (4:ℕ),pow_mul,hp,pow_succ (4:ℤ) j,ha]
      unfold q z
      ring
    exact ⟨12*z+128*z^2+512*z^3,by unfold q; ring⟩

def Quiet (u : ℤ) (r j z i : ℕ) : Prop :=
  ∃ q : ℤ, 16 * |q| ≤ 4^(j+1) ∧
    q*3^r ≡ u*3^(i+z) [ZMOD 4^(j+1)]

def mask (u : ℤ) (r : ℕ) : Mask := fun j z i =>
  if j < 2 ∨ Quiet u r j z i then 1 else atten

theorem factor_three (h : (4:ℤ)^j ∣ a*3^r) : (4:ℤ)^j ∣ a := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at h
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact ((show Nat.Coprime (4:ℤ).natAbs (3:ℤ).natAbs by decide).pow j r).dvd_of_dvd_mul_right h

theorem factor_odd (h : (4:ℤ) ∣ a*b) (hb : Odd b) : (4:ℤ) ∣ a := by
  obtain ⟨x,hx⟩ := hb
  have h₁ : b*b = 4*(x*x+x)+1 := by rw [hx]; ring
  have h₂ : (4:ℤ) ∣ a*b*b := dvd_mul_of_dvd_left h _
  rw [mul_assoc,h₁,mul_add,mul_one] at h₂
  exact (dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right ..) a)).mp h₂

theorem equal_of_close (h : a ≡ b [ZMOD c]) (hab : |b-a| < c) : a = b := by
  have ht := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp h)
    (show (b-a).natAbs < c.natAbs from by
      rw [Int.abs_eq_natAbs] at hab
      omega)
  omega

private theorem shift (u : ℤ) (hj : 2 ≤ j) (i z : ℕ) :
    u*3^(i+4^(j-1)+z) ≡ u*3^(i+z) [ZMOD 4^j] := by
  obtain ⟨p,hp,_⟩ := shift_exact hj
  rw [Nat.add_right_comm,pow_add _ _ (4^(j-1)),hp]
  exact Int.modEq_iff_dvd.mpr ⟨-(u*3^(i+z)*p),by ring⟩

private theorem changed (hu : ¬ 4 ∣ u) (hj : 2 ≤ j) (i z : ℕ) :
    ¬ u*3^(i+4^(j-1)+z) ≡ u*3^(i+z) [ZMOD 4^(j+1)] := by
  obtain ⟨p,hp,ho⟩ := shift_exact hj
  intro h
  rw [Nat.add_right_comm,pow_add _ _ (4^(j-1)),hp,pow_succ] at h
  have hd : (4:ℤ)^j * 4 ∣ 4^j*(u*(3^(i+z)*p)) := by
    convert Int.modEq_iff_dvd.mp h.symm using 1
    ring
  have hx : (4:ℤ) ∣ u*(3^(i+z)*p) := (mul_dvd_mul_iff_left (by positivity)).mp hd
  exact hu (factor_odd hx (((by decide : Odd (3:ℤ)).pow).mul ho))

private theorem exclusive (hu : ¬ 4 ∣ u) (hj : 2 ≤ j) (i z : ℕ)
    (h : Quiet u r j z i) : ¬ Quiet u r j z (i+4^(j-1)) := by
  rintro ⟨b,hb,eb⟩
  obtain ⟨a,ha,ea⟩ := h
  have h₀ : b*3^r ≡ a*3^r [ZMOD 4^j] :=
    ((eb.of_dvd (pow_dvd_pow _ (Nat.le_succ _))).trans
      (shift _ hj i z)).trans (ea.symm.of_dvd (pow_dvd_pow _ (Nat.le_succ _)))
  have h₁ := Int.modEq_iff_dvd.mp h₀
  rw [←sub_mul] at h₁
  have h₂ := Int.modEq_iff_dvd.mpr (factor_three h₁)
  have h₃ : b = a := by
    apply equal_of_close h₂
    rw [pow_succ] at ha hb
    linarith only [ha,hb,abs_sub a b,show 0 < (4:ℤ)^j by positivity]
  subst b
  exact changed hu hj i z (eb.symm.trans ea)

theorem mask_pulses (hu : ¬ 4 ∣ u) (r : ℕ) : Pulses (mask u r) := by
  constructor
  · intro j z i
    unfold mask
    split <;> norm_num [atten]
  intro j hj
  refine ⟨4^(j-1),Nat.pow_le_pow_right (by decide) (by omega),?_,?_⟩
  · intro k hk z i
    have h : Quiet u r k z (i+4^(j-1)) ↔ Quiet u r k z i := by
      have hs := (shift u hj i z).of_dvd (pow_dvd_pow (4:ℤ) (show k+1 ≤ j by omega))
      exact ⟨fun ⟨a,ha,ea⟩ => ⟨a,ha,ea.trans hs⟩,
        fun ⟨a,ha,ea⟩ => ⟨a,ha,ea.trans hs.symm⟩⟩
    simp only [mask,h]
  intro z i
  have he := exclusive (r:=r) hu hj i z
  simp only [mask,not_lt.mpr hj,false_or]
  split <;> split <;> first | exact False.elim (he (by assumption) (by assumption)) | norm_num [atten]

end Bounds.Tao
