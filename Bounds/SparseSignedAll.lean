import Bounds.SparseSignedRate

/-!
Extend any suitable quantitative orbit theorem for constants coprime
to six to a quantitative reachability theorem for all signed constants.
The only hypothesis on the endpoints is that some positive path exists.
-/

namespace Bounds.Signed

def Basic (e : ℕ) (F : ℕ → ℕ) (c : ℤ) (C : ℕ) : Prop :=
  ∀ L x y : ℕ, 0 < x → 0 < 2*(x:ℤ)+c → y%3 ≠ 0 →
    Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
    Orbit c x y → ∃ a b, Counted c x a b y ∧ Fast e F C L (a+b)

def AllPairs (e : ℕ) (F : ℕ → ℕ) (c : ℤ) (C : ℕ) : Prop :=
  ∀ L x y : ℕ, Nat.log 2 x ≤ L → Nat.log 2 y ≤ L →
    (Path c x y ↔ ∃ a b, Counted c x a b y ∧ Nat.log 2 L * (a+b)^e ≤ C * F L)

variable {e C : ℕ} {F : ℕ → ℕ} {c : ℤ}

theorem Budget.allPairs (h : Budget e F c C) : AllPairs e F c C := by
  intro L x y hx hy
  have fits (n : ℕ) (hl : Nat.log 2 n ≤ L) : Fits L n := by
    unfold Fits
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hl))
  exact ⟨fun p => h p (fits x hx) (fits y hy),fun ⟨_,_,p,_⟩ => p.path⟩

namespace Shape

theorem coprime (r : Shape e F) (hc : c.natAbs.Coprime 6) (h : Basic e F c C) :
    Budget e F c (C + r.short c.natAbs) := by
  intro L x y p hx hy
  by_cases high : 0 < 2*x+c
  swap
  · obtain ⟨a,b,q,hq⟩ := p.low (by omega)
    exact ⟨a,b,q,(r.quick (k:=c.natAbs) (by omega)).mono (Nat.le_add_left ..)⟩
  by_cases unit : 3 ∣ y
  · have h3 := Nat.prime_three.coprime_iff_not_dvd.mp
      (hc.of_dvd_right (by decide : 3 ∣ 6)).symm
    obtain ⟨a,b,q⟩ := p.count
    have eq := (q.pure (by omega) unit).2
    subst a
    have hb := (down_size q hx).1
    exact ⟨0,b,q,(r.quick (k:=c.natAbs) (by omega)).mono (Nat.le_add_left ..)⟩
  have hp := p.start
  have hq := p.finish
  have ex := Int.toNat_of_nonneg hp.le
  have ey := Int.toNat_of_nonneg hq.le
  obtain ⟨a,b,q,t⟩ := h L x.toNat y.toNat (by omega) (by omega) (by omega)
    (hx.height hp) (hy.height hq) (by rw [ex,ey]; exact p.orbit)
  rw [ex,ey] at q
  exact ⟨a,b,q,t.mono (Nat.le_add_right ..)⟩

theorem budgets (r : Shape e F)
    (base : ∀ {c : ℤ}, c.natAbs.Coprime 6 → ∃ C, Basic e F c C)
    (c : ℤ) : ∃ C, Budget e F c C := by
  suffices ∀ n : ℕ, ∀ d : ℤ, d.natAbs = n → ∃ C, Budget e F d C from this _ c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hd
    by_cases hz : d = 0
    · subst d
      refine ⟨r.short 0,?_⟩
      intro L x y p hx hy
      obtain ⟨a,b,q⟩ := p.count
      obtain ⟨ha,hb⟩ := zero_size q hx hy
      exact ⟨a,b,q,r.quick (by omega)⟩
    by_cases h2 : 2 ∣ d
    · obtain ⟨u,rfl⟩ := h2
      obtain ⟨C,h⟩ := ih u.natAbs (by omega) u rfl
      exact ⟨_,r.twice h⟩
    by_cases h3 : 3 ∣ d
    · obtain ⟨u,rfl⟩ := h3
      obtain ⟨C,h⟩ := ih u.natAbs (by omega) u rfl
      exact ⟨_,r.triple h⟩
    have hc2 := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣d.natAbs)
    have hc3 := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3∣d.natAbs)
    have hc : d.natAbs.Coprime 6 := hc2.symm.mul_right hc3.symm
    obtain ⟨C,h⟩ := base hc
    exact ⟨_,r.coprime hc h⟩

theorem transfer (r : Shape e F)
    (base : ∀ {c : ℤ}, c.natAbs.Coprime 6 → ∃ C, Basic e F c C)
    (c : ℤ) : ∃ C, AllPairs e F c C := by
  obtain ⟨C,h⟩ := r.budgets base c
  exact ⟨C,h.allPairs⟩

end Shape
end Bounds.Signed
