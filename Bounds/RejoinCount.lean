import Bounds.DensityMean

/-! Counting dyadic restart states via the new unobserved high bits.
The shift is arbitrary, including nonintegral and negative shifts. -/
noncomputable section
namespace Bounds.Rejoin
open Density Finset
open scoped Classical

variable {n s u K x y z z' : ℕ} {w : ℚ}

private def center (u s : ℕ) (w : ℚ) (x : ℕ) : ℚ := (3:ℚ)^u*x/2^s+w

private theorem split_center (u s : ℕ) (w : ℚ) (x : ℕ) :
    ⌊center u s w x⌋ = ⌊center u s w (x%2^s)⌋ + ↑(3^u*(x/2^s):ℕ) := by
  rw [←Int.floor_add_natCast]
  congr 1
  have h : (x:ℚ) = ↑(x%2^s:ℕ)+(2:ℚ)^s*↑(x/2^s:ℕ) := by
    exact_mod_cast (Nat.mod_add_div x (2^s)).symm
  unfold center
  conv_lhs => rw [h]
  push_cast
  field_simp
  ring

private def slot (K : ℕ) (a : ℚ) (z : ℕ) := ((z:ℤ)+K-⌊a⌋).toNat

private theorem slot_bound {a : ℚ} (h : |(z:ℚ)-a| ≤ K) :
    slot K a z < 2*K+1 ∧ (slot K a z:ℤ) = (z:ℤ)+K-⌊a⌋ := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have h₁ : (z:ℤ)-K ≤ ⌊a⌋ := Int.le_floor.mpr (by push_cast;linarith)
  have h₂ : ⌊a⌋ ≤ (z:ℤ)+K := by
    exact_mod_cast (show (⌊a⌋:ℚ) ≤ (z:ℚ)+K by linarith only [hl,Int.floor_le a])
  unfold slot
  omega

private theorem source_eq (hs : s≤n) (hx : x < 2^n) (hy : y < 2^n)
    (hr : x%2^s = y%2^s) (hz : z%2^(n-s) = z'%2^(n-s))
    (h : |(z:ℚ)-center u s w x| ≤ K) (h' : |(z':ℚ)-center u s w y| ≤ K)
    (he : slot K (center u s w x) z = slot K (center u s w y) z') : x=y := by
  have h₁ := (slot_bound h).2
  have h₂ := (slot_bound h').2
  rw [he,split_center,hr] at h₁
  rw [split_center] at h₂
  have h₃ : z + 3^u*(y/2^s) = z' + 3^u*(x/2^s) := by omega
  have h₄ : y/2^s ≡ x/2^s [MOD 2^(n-s)] :=
    Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow (n-s) u)
      (Nat.ModEq.add_left_cancel (show z ≡ z' [MOD 2^(n-s)] from hz)
        (by rw [h₃]))
  have lim (a : ℕ) (ha : a < 2^n) : a/2^s < 2^(n-s) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,Nat.sub_add_cancel hs]
    exact ha
  have hh := h₄.eq_of_lt_of_lt (lim y hy) (lim x hx)
  exact (Nat.mod_add_div x (2^s)).symm.trans (by rw [hr,←hh,Nat.mod_add_div])

private def cells (n : ℕ) (P : ℕ → Prop) := (range n).filter P

private theorem mem_cells {P : ℕ → Prop} : x ∈ cells n P ↔ x<n ∧ P x := by
  simp only [cells,mem_filter,mem_range]

private theorem count_colors (hs : s≤n) (u t K F : ℕ) (w : ℚ)
    (R : ℕ → Prop) (color : ℕ → ℕ) (hc : ∀ x, R x → color x < F)
    (he : ∀ x y, R x → R y → color x = color y → x%2^s = y%2^s) :
    mass (2^n) (fun x => R x ∧ ∃ z : ℕ, best (n-s) z ≤ t ∧
      |(z:ℚ)-((3:ℚ)^u*x/2^s+w)| ≤ K) ≤
    F*(2*(K:ℝ)+1)*mass (2^(n-s)) (fun z => best (n-s) z ≤ t) := by
  let P := fun x => R x ∧ ∃ z : ℕ, best (n-s) z ≤ t ∧ |(z:ℚ)-center u s w x| ≤ K
  let Q := fun z => best (n-s) z ≤ t
  let A := cells (2^n) P
  let B := cells (2^(n-s)) Q
  have spec (x : ℕ) (hx : x ∈ A) : x < 2^n ∧ P x := mem_cells.mp hx
  have h (x : ℕ) (hx : x ∈ A) := (spec x hx).2.2
  choose! f hf using h
  let g := fun x => ((color x,slot K (center u s w x) (f x)),f x%2^(n-s))
  have hcount : A.card ≤ ((range F ×ˢ range (2*K+1)) ×ˢ B).card := by
    apply card_le_card_of_injOn g
    · intro x hx
      obtain ⟨ht,hu⟩ := hf x hx
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hc x (spec x hx).2.1),
        mem_range.mpr (slot_bound hu).1⟩,mem_cells.mpr
          ⟨Nat.mod_lt _ (by positivity),(best_mod ..).trans_le ht⟩⟩
    intro x hx y hy hg
    obtain ⟨hh,ht⟩ := Prod.mk.inj hg
    obtain ⟨hc',hs'⟩ := Prod.mk.inj hh
    exact source_eq hs (spec x hx).1 (spec y hy).1
      (he x y (spec x hx).2.1 (spec y hy).2.1 hc') ht
      (hf x hx).2 (hf y hy).2 hs'
  rw [card_product,card_product,card_range,card_range] at hcount
  change (A.card:ℝ) ≤ F*(2*(K:ℝ)+1)*B.card
  exact_mod_cast hcount

private theorem cancel {v f₀ : ℕ}
    (h : (3^v*x+f₀)%2^s = (3^v*y+f₀)%2^s) : x%2^s = y%2^s :=
  Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow s v)
    (Nat.ModEq.add_right_cancel' f₀ (show 3^v*x+f₀ ≡ 3^v*y+f₀ [MOD 2^s] from h))

theorem count (hs : s≤n) (u v f₀ t K r : ℕ) (w : ℚ) :
    mass (2^n) (fun x => (3^v*x+f₀)%2^s = r ∧ ∃ z : ℕ, best (n-s) z ≤ t ∧
      |(z:ℚ)-((3:ℚ)^u*x/2^s+w)| ≤ K) ≤
    (2*(K:ℝ)+1)*mass (2^(n-s)) (fun z => best (n-s) z ≤ t) := by
  simpa only [Nat.cast_one,one_mul] using
    count_colors hs u t K 1 w (fun x => (3^v*x+f₀)%2^s = r) (fun _ => 0)
      (fun _ _ => Nat.zero_lt_one) (fun _ _ h h' _ => cancel (h.trans h'.symm))

theorem count_dvd (hs : s≤n) (u v f₀ t K F : ℕ) (w : ℚ) (hF : 0<F) :
    mass (2^n) (fun x => 2^s ∣ F*(3^v*x+f₀) ∧ ∃ z : ℕ, best (n-s) z ≤ t ∧
      |(z:ℚ)-((3:ℚ)^u*x/2^s+w)| ≤ K) ≤
    F*(2*(K:ℝ)+1)*mass (2^(n-s)) (fun z => best (n-s) z ≤ t) := by
  let color (x : ℕ) := F*((3^v*x+f₀)%2^s)/2^s
  have h (x : ℕ) (hx : 2^s ∣ F*(3^v*x+f₀)) :
      2^s*color x = F*((3^v*x+f₀)%2^s) := by
    apply Nat.mul_div_cancel'
    exact (Nat.dvd_iff_mod_eq_zero).mpr
      (((Nat.mod_modEq _ _).mul_left F).trans (Nat.modEq_zero_iff_dvd.mpr hx))
  apply count_colors hs u t K F w _ color
  · intro x _
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^s)).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) hF)
  intro x y hx hy he
  apply cancel (v:=v) (f₀:=f₀)
  apply Nat.eq_of_mul_eq_mul_left hF
  rw [←h x hx,←h y hy,he]

theorem count_exact (hs : s≤n) (u d f t r : ℕ) :
    mass (2^n) (fun x => x%2^s = r ∧ ∃ z : ℕ, best (n-s) z ≤ t ∧
      z+d = 3^u*(x/2^s)+f) ≤ mass (2^(n-s)) (fun z => best (n-s) z ≤ t) := by
  let c := (f:ℚ)-d-3^u*r/2^s
  have h := count hs u 0 0 t 0 r c
  simp only [pow_zero,one_mul,add_zero,Nat.cast_zero,mul_zero,zero_add] at h
  apply le_trans _ h
  apply mass_mono le_rfl
  rintro x _ ⟨hr,z,hz,he⟩
  refine ⟨hr,z,hz,abs_nonpos_iff.mpr ?_⟩
  have he' : (z:ℚ)+d=3^u*↑(x/2^s:ℕ)+f := by exact_mod_cast he
  have hx : (x:ℚ) = (r:ℚ)+(2:ℚ)^s*↑(x/2^s:ℕ) := by
    rw [←hr]
    exact_mod_cast (Nat.mod_add_div x (2^s)).symm
  unfold c
  rw [hx,eq_sub_iff_add_eq.mpr he']
  field_simp
  ring

#print axioms count_exact
#print axioms count
#print axioms count_dvd
end Bounds.Rejoin
