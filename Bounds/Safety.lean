import Bounds.Growth

/-! The decreasing safety test. Nonpositive numerators all give false,
so natural-number subtraction suffices throughout. -/

namespace Bounds
open RelaxedCollatz

def Safe : ℕ → ℕ → Prop
  | 0, J => 0 < J
  | q+1, J => 0 < J ∧ ∀ e : ℕ, 2^e ∣ J → Safe q (J/2^e-3^q)

/-- Split off the initial halvings and the first up step. -/
theorem first_up {n q b y : ℕ} (p : Runs n (q+1) b y) :
    ∃ e u k : ℕ, n = 2^e*u ∧ b = e+k ∧ Runs (3*u+1) q k y := by
  induction b generalizing n with
  | zero =>
    cases p with
    | up h => exact ⟨0,n,0,by simp,rfl,h⟩
  | succ b ih =>
    cases p with
    | up h => exact ⟨0,n,b+1,by simp,by omega,h⟩
    | down h =>
      obtain ⟨e,u,k,he,hk,hp⟩ := ih h
      exact ⟨e+1,u,k,by rw [he,pow_succ',Nat.mul_assoc],by omega,hp⟩

theorem div_exp_bound {n e q B : ℕ} (hn : 0 < n)
    (h : 3^q*n < 2^B) (hd : 2^e ∣ n) : e ≤ B := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  exact (Nat.le_of_dvd hn hd).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans h.le)

theorem gap_divides {n e q B : ℕ} (hn : 0 < n)
    (h : 3^q*n < 2^B) : 2^e ∣ 2^B-3^q*n ↔ 2^e ∣ n := by
  constructor
  · intro hd
    have he : e ≤ B := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      exact (Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le _ _)
    have hc := ((show Nat.Coprime 2 3 by decide).pow_left e).pow_right q
    exact hc.dvd_of_dvd_mul_left ((Nat.dvd_sub_iff_right h.le (pow_dvd_pow 2 he)).mp hd)
  · intro hd
    exact Nat.dvd_sub (pow_dvd_pow 2 (div_exp_bound hn h hd)) (dvd_mul_of_dvd_right hd _)

theorem gap_step {n e q B : ℕ} (hn : 0 < n)
    (h : 3^(q+1)*n < 2^B) (hd : 2^e ∣ n) :
    (2^B-3^(q+1)*n)/2^e - 3^q = 2^(B-e) - 3^q*(3*(n/2^e)+1) := by
  have he := div_exp_bound hn h hd
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^e)
  rw [Nat.mul_sub,Nat.mul_div_cancel' ((gap_divides hn h).mpr hd),
    Nat.sub_sub,Nat.mul_sub,Nat.mul_comm (2^e) (2^(B-e)),Nat.pow_sub_mul_pow 2 he]
  congr 1
  rw [Nat.mul_left_comm (2^e) (3^q),Nat.mul_add (2^e),Nat.mul_left_comm (2^e) 3,
    Nat.mul_div_cancel' hd,pow_succ]
  ring

/-- Exact identification of the recursive obstruction test with the
largest product over legal words. -/
theorem safe_iff {n : ℕ} (hn : 0 < n) (q B : ℕ) :
    Safe q (2^B-3^q*n) ↔ G n q < 2^B := by
  induction q generalizing n B with
  | zero =>
    obtain ⟨b,y,p,he⟩ := G_attained hn 0
    have h := product_bounds p hn
    simp only [pow_zero,one_mul] at h
    rw [Safe,pow_zero,one_mul,he]
    omega
  | succ q ih =>
    rw [Safe]
    constructor
    · rintro ⟨hJ,hs⟩
      have h : 3^(q+1)*n < 2^B := by omega
      obtain ⟨b,y,p,he⟩ := G_attained hn (q+1)
      obtain ⟨e,u,k,hn',hb,hp⟩ := first_up p
      have hd : 2^e ∣ n := ⟨u,hn'⟩
      have he' := div_exp_bound hn h hd
      have hs' := hs e ((gap_divides hn h).mpr hd)
      rw [gap_step hn h hd,Nat.div_eq_of_eq_mul_right (by positivity) hn'] at hs'
      have ht := (ih (by omega : 0 < 3*u+1) (B-e)).mp hs'
      have ht' := (le_G (by omega) hp).trans_lt ht
      rw [he,hb,pow_add,Nat.mul_assoc]
      have hu := Nat.mul_lt_mul_of_pos_left ht' (by positivity : 0 < 2^e)
      rwa [← pow_add,Nat.add_sub_of_le he'] at hu
    · intro h
      have hl := (G_ge hn (q+1)).trans_lt h
      refine ⟨by omega,?_⟩
      intro e hd
      have hd' := (gap_divides hn hl).mp hd
      have he := div_exp_bound hn hl hd'
      rw [gap_step hn hl hd',ih (by omega : 0 < 3*(n/2^e)+1)]
      obtain ⟨k,y,p,hy⟩ := G_attained (by omega : 0 < 3*(n/2^e)+1) q
      have route := (Runs.halve (n/2^e) e).append (Runs.up p)
      rw [Nat.mul_div_cancel' hd',Nat.zero_add] at route
      have hp := (le_G hn route).trans_lt h
      rw [pow_add,Nat.mul_assoc] at hp
      apply (Nat.mul_lt_mul_left (by positivity : 0 < 2^e)).mp
      rwa [hy,← pow_add,Nat.add_sub_of_le he]

end Bounds
