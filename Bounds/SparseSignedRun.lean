import Bounds.Signed

/-!
Counted paths for 3x+c on positive integers. The endpoints are integers
so a negative c is handled without any convention on natural subtraction.
-/

namespace Bounds.Signed
open RelaxedCollatz

inductive Counted (c : ℤ) : ℤ → ℕ → ℕ → ℤ → Prop
  | nil {x} : 0 < x → Counted c x 0 0 x
  | up {x y a b} : 0 < x → Counted c (3*x+c) a b y → Counted c x (a+1) b y
  | down {x y a b} : Counted c x a b y → Counted c (2*x) a (b+1) y

variable {c x y z : ℤ} {a b i j : ℕ}

theorem Counted.path (p : Counted c x a b y) : Path c x y := by
  induction p with
  | nil h => exact .nil h
  | up h _ ih => exact .up h ih
  | down _ ih => exact .down ih

theorem Path.count (p : Path c x y) : ∃ a b, Counted c x a b y := by
  induction p with
  | nil h => exact ⟨_,_,.nil h⟩
  | up h _ ih =>
    obtain ⟨_,_,q⟩ := ih
    exact ⟨_,_,.up h q⟩
  | down _ ih =>
    obtain ⟨_,_,q⟩ := ih
    exact ⟨_,_,.down q⟩

theorem Counted.append (p : Counted c x a b y) (q : Counted c y i j z) :
    Counted c x (a+i) (b+j) z := by
  induction p with
  | nil _ => simpa using q
  | up h _ ih =>
    rw [Nat.succ_add]
    exact .up h (ih q)
  | down _ ih =>
    rw [Nat.succ_add]
    exact .down (ih q)

/-- Transfer a simultaneous translation while keeping both counts.
Positivity follows from the source for positive c and backwards from
the target for negative c. -/
theorem Counted.translate {X Y : ℕ} {t : ℤ} (p : Runs X a b Y)
    (hx : 0 < x) (hy : 0 < y) (hX : x = c*X+2^b*t) (hY : y = c*Y+3^a*t) :
    Counted c x a b y := by
  suffices ∀ u q : ℤ, (0 < u ∨ c ≤ 0) → u = c*X+2^b*q → y = c*Y+3^a*q →
      Counted c u a b y from this x t (.inl hx) hX hY
  clear hX hY hx t
  induction p with
  | nil =>
    intro u q _ hU hY
    simp only [pow_zero,one_mul] at hU hY
    rw [hU,← hY]
    exact .nil hy
  | @up X Y a b p ih =>
    intro u q hu hU hY
    have p' : Counted c (3*u+c) a b y := by
      apply ih _ (3*q) (by omega)
      · rw [hU]; push_cast; ring
      · rw [hY,pow_succ]; ring
    exact .up (by have := p'.path.start; omega) p'
  | @down X Y a b p ih =>
    intro u q hu hU hY
    have he : u = 2*(c*X+2^b*q) := by rw [hU,pow_succ]; push_cast; ring
    rw [he]
    exact .down (ih _ q (by omega) rfl hY)

theorem Orbit.trans (p : Orbit c x y) (q : Orbit c y z) : Orbit c x z := by
  obtain ⟨a,b,u,hu⟩ := p
  obtain ⟨i,j,v,hv⟩ := q
  refine ⟨a+i,b+j,2^b*v+3^i*u,?_⟩
  rw [pow_add,pow_add]
  linear_combination 2^b*hv + 3^i*hu

private theorem missing {u P : ℕ} (hP : 0 < P)
    (h : u^P ≡ 1 [MOD c.natAbs]) (a : ℕ) :
    ∃ i : ℕ, c ∣ (u:ℤ)^(a+i)-1 := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left a hP)
  have he : u^(a+i) ≡ 1 [MOD c.natAbs] := by
    rw [← hi,pow_mul]
    simpa using h.pow a
  have hd := Int.natAbs_dvd.mp (Nat.modEq_iff_dvd.mp he.symm)
  push_cast at hd
  exact ⟨i,hd⟩

theorem Orbit.symm (h : Orbit c x y) (hc : c.natAbs.Coprime 6) : Orbit c y x := by
  obtain ⟨P,hP,h₂,h₃⟩ := commonPeriod hc
  obtain ⟨a,b,t,ht⟩ := h
  obtain ⟨i,u,hu⟩ := missing hP h₃ a
  obtain ⟨j,v,hv⟩ := missing hP h₂ b
  refine ⟨i,j, v*3^i*y - u*2^j*x - t*3^i*2^j,?_⟩
  push_cast at hu hv
  rw [pow_add] at hu hv
  linear_combination 3^i*y*hv - 2^j*x*hu - 3^i*2^j*ht

private theorem bound_finite (p : ℕ → ℕ → Prop) (T : ℕ)
    (mono : ∀ x n m, p x n → n ≤ m → p x m)
    (h : ∀ x, x ≤ T → ∃ n, p x n) : ∃ n, ∀ x, x ≤ T → p x n := by
  induction T with
  | zero =>
    obtain ⟨n,hn⟩ := h 0 le_rfl
    exact ⟨n,fun x hx => by rwa [show x = 0 by omega]⟩
  | succ t ih =>
    obtain ⟨n,hn⟩ := ih (fun x hx => h x (by omega))
    obtain ⟨m,hm⟩ := h (t+1) le_rfl
    refine ⟨n+m,?_⟩
    intro x hx
    rcases Nat.eq_or_lt_of_le hx with rfl|h'
    · exact mono _ _ _ hm (by omega)
    · exact mono _ _ _ (hn _ (by omega)) (by omega)

/-- A finite bridge between bounded endpoints satisfying the orbit test. -/
theorem bridge (hc : c.natAbs.Coprime 6) (T : ℕ) :
    ∃ M : ℕ, ∀ x : ℕ, x ≤ T → ∀ y : ℕ, y ≤ T → 0 < x → 0 < 2*(x:ℤ)+c →
      y%3 ≠ 0 → Orbit c x y → ∃ a b, Counted c x a b y ∧ a+b ≤ M := by
  let Q (x y M : ℕ) := 0 < x → 0 < 2*(x:ℤ)+c → y%3 ≠ 0 → Orbit c x y →
    ∃ a b, Counted c x a b y ∧ a+b ≤ M
  have mono (x y n m : ℕ) (h : Q x y n) (hn : n ≤ m) : Q x y m := by
    intro hx hx' hy ho
    obtain ⟨a,b,p,hp⟩ := h hx hx' hy ho
    exact ⟨a,b,p,hp.trans hn⟩
  apply bound_finite (fun x M => ∀ y : ℕ, y ≤ T → Q x y M) T
    (fun x n m h hn y hy => mono x y n m (h y hy) hn)
  intro x _
  apply bound_finite (Q x) T (mono x)
  intro y _
  by_cases ok : 0 < x ∧ 0 < 2*(x:ℤ)+c ∧ y%3 ≠ 0 ∧ Orbit c x y
  · obtain ⟨hx,hx',hy,ho⟩ := ok
    have hu : ¬(3:ℤ) ∣ y := by omega
    obtain ⟨a,b,p⟩ := ((reach_iff hc (by omega) hx' (by omega) hu).mpr ho).count
    exact ⟨a+b,fun _ _ _ _ => ⟨a,b,p,le_rfl⟩⟩
  · exact ⟨0,fun hx hx' hy ho => False.elim (ok ⟨hx,hx',hy,ho⟩)⟩

end Bounds.Signed
