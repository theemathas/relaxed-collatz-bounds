import Bounds.MomentScale
import Bounds.SparseSignedSample

/-! Reduction of the log/log-log saving to one arithmetic estimate on a
finite range of bit lengths. No further path hypotheses are needed. -/

namespace Bounds.Moment
open Signed Saving RelaxedCollatz

def Arithmetic : Prop :=
  ∀ {s m J K L x y a b : ℕ}, 1000000 ≤ s → 2^(4*(s*(Nat.log 2 s+1))) ≤ m →
    m^100 ≤ L → L ≤ 2^(s^2) → J ≤ m^2 → K ≤ 2^(L/s) →
    2^L ≤ x → x ≤ 2^(L+1) → SparseEq J K L x y a b →
    s*b ≤ 100000*(m+J+1)*L

variable {R K D s m L x y : ℕ} {c : ℤ} {rev : Bool}

def rate (R : ℕ) := 4*100000*(R+1)+1

theorem price (arith : Arithmetic) (prog : Blocks c rev R) (hR : 0 < R)
    (p : Fits R s m L) (hx : 0 < x) (hl : Nat.log 2 x ≤ L) :
    s*prog.price x ≤ (rate R+2+2*R)*L^2 := by
  obtain ⟨hJ,hfloor,hroom⟩ := p.allow hR
  have hs : 0 < s := (by decide : 0 < 1000000).trans_le p.large
  have hm : 0 < m := (Nat.zero_le _).trans_lt p.lower
  let f := fun t => if Nat.log 2 t ≤ L then prog.price t else 0
  have hq : ∀ t, 0 < t → f t ≤ (2*R)*(Nat.log 2 t)^2 := by
    intro t ht
    unfold f
    split
    · exact prog.base t ht
    · omega
  have step : ∀ t, 0 < t → m^102 ≤ Nat.log 2 t →
      s*f t ≤ 2*(Nat.log 2 t)^2 ∨
      ∃ u, 0 < u ∧ m + Nat.log 2 u ≤ Nat.log 2 t ∧
        s*f t ≤ rate R*(m*Nat.log 2 t) + s*f u := by
    intro t ht hn
    by_cases small : Nat.log 2 t ≤ L
    swap
    · left; simp [f,small]
    have h := prog.local_step (D:=100000) hR hs hm ht (fun {_ _ _ _ _} _ hi lo _ hk hu hu' eq =>
      arith p.large p.size (by omega) (hi.trans (small.trans p.upper)) hJ hk hu hu' eq)
      (hfloor.trans hn)
    simp only [f,if_pos small]
    rcases h with h|⟨u,hu,hg,hh⟩
    · exact .inl h
    refine .inr ⟨u,hu,hg,?_⟩
    rw [if_pos (show Nat.log 2 u ≤ L by omega)]
    exact hh
  have h := total f (m^102) hm hq step hx
  rw [show f x = prog.price x from if_pos hl] at h
  apply absorb _ hs p.room
  exact h.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)) _)

theorem transfer (arith : Arithmetic) (prog : Blocks c rev R) (hR : 0 < R) :
    ∃ C, ∀ L x : ℕ, Valid c rev x → Nat.log 2 x ≤ L →
      ∃ y a b, Valid c rev y ∧ y ≤ 2^R ∧ Route c rev x a b y ∧
        Nat.log 2 L*(a+b) ≤ C*overhead L*L^2 := by
  let A := rate R+2+2*R
  let B := 2^(1000000+R)*(2*R)
  refine ⟨2048*A+B,?_⟩
  intro L x hx hl
  obtain ⟨y,a,b,hy,hb,p,hp⟩ := prog.attained hx
  refine ⟨y,a,b,hy,hb,p,?_⟩
  apply (Nat.mul_le_mul_left _ hp).trans
  by_cases h : 1000000+R ≤ Nat.log 2 (Nat.log 2 L)
  · obtain ⟨s,m,hs⟩ := choose h
    have h₁ := price arith prog hR hs hx.pos hl
    calc
      _ ≤ 2048*overhead L*s*prog.price x := Nat.mul_le_mul_right _ hs.rate
      _ = 2048*overhead L*(s*prog.price x) := mul_assoc ..
      _ ≤ 2048*overhead L*(A*L^2) := Nat.mul_le_mul_left _ h₁
      _ = 2048*A*overhead L*L^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · have hn : Nat.log 2 L ≤ 2^(1000000+R) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 L)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have h₂ := (prog.base x hx.pos).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2))
    calc
      _ ≤ 2^(1000000+R)*(2*R*L^2) := Nat.mul_le_mul hn h₂
      _ = B*L^2 := (mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans
        (Nat.le_mul_of_pos_right _ (by unfold overhead; omega)))

end Bounds.Moment
