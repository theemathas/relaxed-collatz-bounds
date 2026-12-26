import Bounds.SparseSignedMoment

/-! If the bit length of the required block is linear in the saving
parameter, a full logarithm can be saved uniformly. -/

namespace Bounds.LogSaving
open RelaxedCollatz Signed Saving

def Input : Prop := ∀ s : ℕ, 1000000 ≤ s → SampleEstimate s (2^(4*s)) 100000

variable {c : ℤ} {rev : Bool} {R s m L : ℕ}

theorem room (hs : 0 < s) (hr : R ≤ s) (hl : 8*s ≤ Nat.log 2 L) :
    s*floorSize s (2^(4*s)) R ≤ L := by
  have hz : L ≠ 0 := by
    rintro rfl
    simp at hl
    omega
  have h : s ≤ 2^s := Nat.lt_two_pow_self.le
  let m := 2^(4*s)
  calc
    _ ≤ 2^s*(2^s*(2^s*(m+m))) :=
      Nat.mul_le_mul h (Nat.mul_le_mul h (Nat.mul_le_mul (hr.trans h)
        (Nat.add_le_add_left (show 1 ≤ m from Nat.succ_le_of_lt (by unfold m; positivity)) _)))
    _ = 2^(s+(s+(s+(1+4*s)))) := by
      unfold m
      simp only [pow_add,pow_one,two_mul]
    _ ≤ 2^(8*s) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ L := Nat.pow_le_of_le_log hz hl

theorem price (a : Input) (p : Blocks c rev R) (hr : 0 < R)
    (hs : 1000000+3*R ≤ s) (hl : 8*s ≤ Nat.log 2 L) (x : ℕ)
    (hx : 0 < x) (he : Nat.log 2 x ≤ L) :
    s*p.price x ≤ (4*100000*(R+1)+1+2+2*R)*L^2 := by
  have ps : 0 < s := by omega
  let m := 2^(4*s)
  have hm : 0 < m := by unfold m; positivity
  have step := fun (x : ℕ) (hx : 0 < x) =>
    p.sample_step hr ps hm (a s (by omega)) hx
  have h := total p.price _ hm p.base step hx
  apply absorb _ ps (room ps (by omega : 3*R ≤ s) hl)
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)) _)

theorem transfer (a : Input) (p : Blocks c rev R) (hr : 0 < R) :
    ∃ C, ∀ L x : ℕ, Valid c rev x → Nat.log 2 x ≤ L →
      ∃ y i j, Valid c rev y ∧ y ≤ 2^R ∧ Route c rev x i j y ∧
        Nat.log 2 L*(i+j) ≤ C*L^2 := by
  let A := 4*100000*(R+1)+1+2+2*R
  let B := 8*(1000000+3*R)*(2*R)
  refine ⟨16*A+B,?_⟩
  intro L x hx hl
  obtain ⟨y,i,j,hy,hb,t,hp⟩ := p.attained hx
  refine ⟨y,i,j,hy,hb,t,?_⟩
  apply (Nat.mul_le_mul_left _ hp).trans
  let s := Nat.log 2 L / 8
  by_cases hs : 1000000+3*R ≤ s
  · have h₁ := price a p hr hs (by unfold s; omega) x hx.pos hl
    calc
      _ ≤ 16*s*p.price x := Nat.mul_le_mul_right _ (by unfold s at *; omega)
      _ = 16*(s*p.price x) := mul_assoc ..
      _ ≤ 16*(A*L^2) := Nat.mul_le_mul_left _ h₁
      _ = 16*A*L^2 := (mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  · have hn : Nat.log 2 L ≤ 8*(1000000+3*R) := by unfold s at hs; omega
    have h₂ := (p.base x hx.pos).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2))
    calc
      _ ≤ 8*(1000000+3*R)*(2*R*L^2) := Nat.mul_le_mul hn h₂
      _ = B*L^2 := (mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)

end Bounds.LogSaving
