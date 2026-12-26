import Bounds.LiftWord

/-! Lift residues into whole blocks of odd numbers. We start at
block one, which avoids the translation at the lower endpoint. -/

namespace Bounds.Resample
open Tao Prefix Finset

variable {x y r b z j l v u R M N Q : ℕ} {w : Word}

def site (R j v : ℕ) := v + R*(2*(j+1) + (1-v%2))

theorem site_mod (R j v : ℕ) : site R j v ≡ v [MOD R] := by
  simp [site,Nat.ModEq]

theorem site_odd (r j v : ℕ) : site (3^r) j v % 2 = 1 := by
  have h : 3^r%2 = 1 := by rw [Nat.pow_mod]; norm_num
  unfold site
  rw [Nat.add_mod,Nat.mul_mod,h]
  omega

theorem site_lo (R j v : ℕ) : 2*R*(j+1) ≤ site R j v := by
  unfold site
  rw [mul_add _ _ (1-_),←mul_assoc R 2,mul_comm R 2]
  omega

theorem site_hi (hv : v < R) (j : ℕ) : site R j v < 2*R*(j+2) := by
  unfold site
  have h := Nat.mul_le_mul_left R (show 1-v%2 ≤ 1 by omega)
  rw [mul_add _ _ (1-_)]
  linarith only [h,hv]

theorem site_inj (hv : v < R) (hu : u < R) (h : site R j v = site R l u) :
    j = l ∧ v = u := by
  have he : v ≡ u [MOD R] := (site_mod R j v).symm.trans (by rw [h]; exact site_mod R l u)
  have e : v = u := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hu] using he
  subst u
  unfold site at h
  have := Nat.eq_of_mul_eq_mul_left (show 0<R by omega) (Nat.add_left_cancel h)
  exact ⟨by omega,rfl⟩

theorem value_odd (hw : w ∈ words b r) (hr : 0 < r) : value w%2=1 ∧ 0 < b := by
  induction b generalizing w r with
  | zero =>
    cases r
    · omega
    simp at hw
  | succ b ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [words_succ,mem_union,mem_image] at hw
    refine ⟨?_,Nat.succ_pos _⟩
    rcases hw with h|⟨v,h,rfl⟩
    · exact (ih h (by omega)).1
    rw [value_succ (mem_words.mp h).1]
    cases r with
    | zero =>
      cases b
      · simp at h
        simp [h,value]
      simp at h
    | succ r =>
      obtain ⟨ho,hb⟩ := ih h (by omega)
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [pow_succ]; omega

def src (r b y : ℕ) (w : Word) := (2^b*y - value w)/3^r / 2

theorem src_eq (hw : w ∈ words b r) (hr : 0 < r)
    (hy : 3^r ≤ y) (hv : y ≡ res r b w [MOD 3^r]) :
    2^b*y = 3^r*(2*src r b y w+1) + value w := by
  have h : value w < 2^b*y := (value_bound hw).trans_le (Nat.mul_le_mul_left _ hy)
  have hd := (Nat.modEq_iff_dvd' h.le).mp (res_iff.mp hv).symm
  obtain ⟨x,hx⟩ := hd
  have ho : x%2=1 := by
    obtain ⟨ho,hb⟩ := value_odd hw hr
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    have he : 2^(a+1)*y = 3^r*x + value w := by
      rw [←hx,Nat.sub_add_cancel h.le]
    rw [pow_succ,mul_right_comm (2^a) 2] at he
    have hh := congrArg (·%2) he
    have ht : 3^r%2 = 1 := by rw [Nat.pow_mod]; norm_num
    change _ * 2 % 2 = (3^r*x+value w)%2 at hh
    rw [Nat.add_mod,ho,Nat.mul_mod (3^r),ht,one_mul] at hh
    omega
  rw [src,hx,Nat.mul_div_cancel_left _ (by positivity),show 2*(x/2)+1=x by omega]
  omega

theorem src_lt (hw : w ∈ words b r) (hr : 0 < r)
    (hy : 3^r ≤ y) (hv : y ≡ res r b w [MOD 3^r])
    (hn : 2^b*y < 3^r*(2*N)) : src r b y w < N := by
  rw [src_eq hw hr hy hv] at hn
  have := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right ..) hn)
  omega

end Bounds.Resample
