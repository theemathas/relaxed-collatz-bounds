import RelaxedCollatz

/-! Iteration of a fixed contraction with logarithmic cost. -/

namespace Bounds
open RelaxedCollatz

/-- Total operation budget for a path. For positive starts the upstream
`Runs.reach` theorem maps every witness into `Reach`. -/
def Within (x y budget : ℕ) : Prop :=
  ∃ a b, Runs x a b y ∧ a + b ≤ budget

theorem Within.weaken {x y n m : ℕ} (p : Within x y n) (hn : n ≤ m) :
    Within x y m := by
  obtain ⟨a,b,h,k⟩ := p
  exact ⟨a,b,h,k.trans hn⟩

theorem Within.append {x y z n m : ℕ} (p : Within x y n) (q : Within y z m) :
    Within x z (n+m) := by
  obtain ⟨a,b,h,k⟩ := p
  obtain ⟨i,j,g,l⟩ := q
  exact ⟨a+i,b+j,h.append g,by omega⟩

theorem Within.pos {x y n : ℕ} (p : Within x y n) (hx : 0 < x) : 0 < y := by
  obtain ⟨a,b,h,hb⟩ := p
  clear hb
  induction h with
  | nil => exact hx
  | up _ ih => exact ih (by omega)
  | down _ ih => exact ih (by omega)

theorem reach_within {x y : ℕ} (p : Reach x y) : ∃ n, Within x y n := by
  induction p with
  | refl => exact ⟨0,0,0,.nil _,by decide⟩
  | @tail u v _ h ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,hn.append ?_⟩
    rcases h.2 with rfl | ⟨he,rfl⟩
    · exact ⟨1,0,.up (.nil _),by decide⟩
    · have hd := Runs.down (Runs.nil (u/2))
      rw [show 2*(u/2) = u by omega] at hd
      exact ⟨0,1,hd,by decide⟩

theorem small_bound (t : ℕ) : ∃ m, ∀ x : ℕ, 0 < x → x ≤ t → Within x 1 m := by
  induction t with
  | zero => exact ⟨0,fun x hx h => by omega⟩
  | succ t ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := reach_within (relaxed_collatz (t+1) (by omega))
    refine ⟨m+n,?_⟩
    intro x hx h
    rcases Nat.eq_or_lt_of_le h with rfl|h
    · exact hn.weaken (by omega)
    · exact (hm x hx (by omega)).weaken (by omega)

/-- A decrease by the fixed factor 2000/2001. -/
def Descent (x budget : ℕ) : Prop :=
  ∃ y : ℕ, Within x y budget ∧ 2001*y ≤ 2000*x

theorem Descent.weaken {x n m : ℕ} (p : Descent x n) (hn : n ≤ m) :
    Descent x m := by
  obtain ⟨y,hy,h⟩ := p
  exact ⟨y,hy.weaken hn,h⟩

/-- A bounded number of decreases suffices to halve the input. Use an
additive progress invariant in the original input to avoid big powers. -/
theorem halve {t k : ℕ}
    (hd : ∀ x, t ≤ x → Descent x (k * Nat.log 2 x))
    {x : ℕ} (hx : 2*t ≤ x) :
    ∃ z, Within x z (4002 * (k * Nat.log 2 x)) ∧ 2*z ≤ x := by
  suffices ∀ i : ℕ, ∃ y, Within x y (i * (k * Nat.log 2 x)) ∧ y ≤ x ∧
      (2*y ≤ x ∨ 4002*y + i*x ≤ 4002*x) by
    obtain ⟨z,hz,_,h⟩ := this 4002
    exact ⟨z,hz,by omega⟩
  intro i
  induction i with
  | zero => exact ⟨x,⟨0,0,.nil _,by simp⟩,by omega,by simp⟩
  | succ i ih =>
    obtain ⟨y,hy,hyx,h⟩ := ih
    rw [Nat.succ_mul, Nat.succ_mul]
    by_cases hs : 2*y ≤ x
    · exact ⟨y,hy.weaken (by omega),hyx,.inl hs⟩
    obtain ⟨z,hz,hzy⟩ := hd y (by omega)
    have hm := Nat.mul_le_mul_left k (Nat.log_mono_right (b:=2) hyx)
    exact ⟨z,hy.append (hz.weaken hm),by omega,.inr (by omega)⟩

/-- Explicit big-O quantifiers. The logarithm is the floor in base two. -/
theorem quadratic_of_descent {t k : ℕ}
    (hd : ∀ x, t ≤ x → Descent x (k * Nat.log 2 x)) :
    ∃ C : ℕ, ∀ x : ℕ, 2 ≤ x →
      ∃ a b : ℕ, Runs x a b 1 ∧ a+b ≤ C * (Nat.log 2 x)^2 := by
  obtain ⟨m,hm⟩ := small_bound (2*t)
  let K := 4002*k
  have all : ∀ x : ℕ, 0 < x → Within x 1 (K * (Nat.log 2 x)^2 + m) := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases hs : x ≤ 2*t
      · exact (hm x hx hs).weaken (by omega)
      obtain ⟨z,hz,h⟩ := halve hd (by omega : 2*t ≤ x)
      have hp := hz.pos hx
      have hl : Nat.log 2 z + 1 ≤ Nat.log 2 x := by
        rw [← Nat.log_mul_base (by decide) hp.ne']
        exact Nat.log_mono_right (by omega)
      have hb : Nat.log 2 x + (Nat.log 2 z)^2 ≤ (Nat.log 2 x)^2 := by
        have h' := Nat.mul_le_mul_left (Nat.log 2 x) hl
        have h'' := Nat.mul_le_mul_left (Nat.log 2 z) (show Nat.log 2 z ≤ Nat.log 2 x by omega)
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (Nat.log 2 x) (Nat.log 2 z)] at h'
        rw [sq,sq]
        omega
      apply (hz.append (ih z (by omega) hp)).weaken
      rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.mul_add]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left K hb) _
  refine ⟨K+m,?_⟩
  intro x hx
  have hp : 1 ≤ (Nat.log 2 x)^2 := Nat.one_le_pow _ _ (Nat.log_pos (by decide) hx)
  change Within x 1 _
  apply (all x (by omega)).weaken
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right m hp) _

end Bounds
