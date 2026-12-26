import Bounds.Saving

/-! Choose an arithmetic parameter s of order log L / log log L, and
maintain a single m and s throughout the descent. Here L is an upper
bound on the initial bit length. -/

namespace Bounds.Moment
open Saving

def size (s : ℕ) := 2^(4*(s*(Nat.log 2 s+1)))
def overhead (L : ℕ) := Nat.log 2 (Nat.log 2 L)+1

variable {s m R L n V : ℕ}

theorem size_ge (s : ℕ) : 4*s < size s := by
  have h : 1 ≤ Nat.log 2 s+1 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right s h))
    Nat.lt_two_pow_self

theorem log_room (hn : 64 ≤ n) :
    2048^2*(n+1)^2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      _ ≤ 2048^2*((n+1)^2*2) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = 2048^2*(n+1)^2*2 := by ring
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

structure Fits (R s m L : ℕ) : Prop where
  large : 1000000 ≤ s
  coeff : R ≤ s
  size : 2^(4*(s*(Nat.log 2 s+1))) ≤ m
  upper : L ≤ 2^(s^2)
  room : s*m^102 ≤ L
  lower : 4*s < m
  rate : Nat.log 2 L ≤ 2048*overhead L*s

theorem choose (hl : 1000000+R ≤ Nat.log 2 (Nat.log 2 L)) :
    ∃ s m, Fits R s m L := by
  let n := Nat.log 2 L
  let k := Nat.log 2 n
  let v := 1024*(k+1)
  let s := n/v
  have hk : 1000000+R ≤ k := hl
  have hn : 0 < n := by
    by_contra! h
    have : n=0 := by omega
    simp [k,this] at hk
  have hv : 0 < v := by unfold v; positivity
  have hs : 2048*(k+1) ≤ s := by
    apply (Nat.le_div_iff_mul_le hv).mpr
    apply le_trans _ ((log_room (by omega : 64 ≤ k)).trans (Nat.pow_log_le_self _ hn.ne'))
    unfold v
    nlinarith
  have ps : 0 < s := by omega
  have hs' : n < 2048*(k+1)*s := by
    calc
      _ < (s+1)*v := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hv
      _ ≤ (2*s)*v := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by unfold v; ring
  refine ⟨s,size s,by omega,by omega,le_rfl,?_,?_,size_ge _,hs'.le⟩
  · have h : n < s^2 := hs'.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ hs)
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le.trans
      (Nat.pow_le_pow_right (by decide) h)
  · have hL : 0 < L := by
      by_contra! h
      have : L=0 := by omega
      simp [n,this] at hn
    have hlog : Nat.log 2 s ≤ k := Nat.log_mono_right (Nat.div_le_self n v)
    have hs1 : s*(Nat.log 2 s+1) ≤ s*(k+1) := Nat.mul_le_mul_left _ (by omega)
    have hs2 : s*(1024*(k+1)) ≤ n := by
      change n/v * v ≤ n
      rw [mul_comm]
      exact Nat.mul_div_le _ _
    have hs3 : s ≤ s*(k+1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [show s*(1024*(k+1))=1024*(s*(k+1)) by ring] at hs2
    calc
      _ ≤ 2^s*(size s)^102 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2^(s+4*(s*(Nat.log 2 s+1))*102) := by unfold size; rw [←pow_mul,pow_add]
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_log_le_self 2 hL.ne'

theorem Fits.allow (p : Fits R s m L) (hR : 0 < R) :
    R*m ≤ m^2 ∧ floorSize s m (3*R) ≤ m^102 ∧ m^100+R*m ≤ m^102 := by
  have hl := p.lower
  have hr := p.coeff
  have hm : 2 ≤ m := by omega
  have h1 : R*m ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : m+1 ≤ m^2 := by nlinarith
  refine ⟨h1,?_,?_⟩
  · calc
      _ ≤ m*(m*m^2) := Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (by omega) h2)
      _ = m^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  · have h3 : m^2 ≤ m^100 := Nat.pow_le_pow_right (by omega) (by decide)
    have h5 : 2*m^100 ≤ m^100*m^2 := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    rw [show m^102=m^100*m^2 by rw [←pow_add]]
    omega

end Bounds.Moment
