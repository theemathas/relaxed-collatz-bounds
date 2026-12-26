import Bounds.PriceMeanTrace

/-! Existence, periodicity and concatenation of minimum weighted costs. -/

noncomputable section
namespace Bounds.Price
open Density Finset
open scoped Classical

variable {x a b y e j i : ℕ}

theorem A_le_short (t : ℝ) (p : Trace x a b y e) (ha : a ≤ b) :
    A t b x ≤ a + t*e := by
  apply min'_le
  have h : (a,e) ∈ options b x :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),
      mem_range.mpr (Nat.lt_succ_of_le (p.exceptions.trans ha))⟩,y,p⟩
  exact mem_image.mpr ⟨_,h,rfl⟩

theorem A_ordinary (t : ℝ) (b x : ℕ) : A t b x ≤ ups b x := by
  obtain ⟨_,h⟩ := ups_trace b x
  simpa using A_le_short t h (ups_le b x)

theorem A_bound (t : ℝ) (_ht : 0 ≤ t) (b x : ℕ) : A t b x ≤ b :=
  (A_ordinary t b x).trans (by exact_mod_cast ups_le b x)

theorem A_run (t : ℝ) (_ht : 0 ≤ t) (b x : ℕ) :
    ∃ a y e, Trace x a b y e ∧ A t b x = a + t*e := by
  have h : A t b x ∈ (options b x).image (fun j => (j.1:ℝ)+t*j.2) := min'_mem _ _
  obtain ⟨⟨a,e⟩,hs,he⟩ := mem_image.mp h
  obtain ⟨y,p⟩ := (mem_filter.mp hs).2
  exact ⟨a,y,e,p,he.symm⟩

theorem A_nonneg (t : ℝ) (ht : 0 ≤ t) (b x : ℕ) : 0 ≤ A t b x := by
  obtain ⟨_,_,_,_,h⟩ := A_run t ht b x
  rw [h]
  positivity

theorem A_zero (t : ℝ) (ht : 0 ≤ t) (x : ℕ) : A t 0 x = 0 := by
  simpa using le_antisymm (A_bound t ht 0 x) (by simpa using A_nonneg t ht 0 x)

theorem A_le (t : ℝ) (ht : 0 ≤ t) (p : Trace x a b y e) :
    A t b x ≤ a+t*e := by
  by_cases h : a ≤ b
  · exact A_le_short t p h
  have ha : (b:ℝ) ≤ a := by exact_mod_cast (by omega : b ≤ a)
  exact (A_bound t ht _ _).trans (ha.trans (le_add_of_nonneg_right (by positivity)))

theorem A_stable (t : ℝ) (ht : 0 ≤ t) (p : Trace x a b y e)
    (he : A t b x = a+t*e) : Stable x a b y e := by
  obtain ⟨u,z,f,q,hu,hf,h⟩ := trim p
  have h' := A_le t ht q.path
  have he' : (a:ℝ) ≤ u := by
    linarith only [he,h',mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hf) ht]
  have hua : u = a := le_antisymm hu (by exact_mod_cast he')
  obtain ⟨rfl,rfl⟩ := h hua
  rwa [← hua]

theorem A_mono (t : ℝ) (ht : 0 ≤ t) (hi : i ≤ b) (x : ℕ) : A t i x ≤ A t b x := by
  obtain ⟨a,y,e,p,he⟩ := A_run t ht b x
  obtain ⟨u,z,f,q,hu,hf⟩ := cut p hi
  rw [he]
  exact (A_le t ht q).trans (add_le_add (by exact_mod_cast hu)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hf) ht))

theorem A_append (t : ℝ) (ht : 0 ≤ t) (p : Trace x a b y e) (j : ℕ) :
    A t (b+j) x ≤ a+t*e+A t j y := by
  obtain ⟨u,z,f,q,hq⟩ := A_run t ht j y
  have h := A_le t ht (p.append q)
  rw [hq]
  push_cast at h
  linarith only [h]

theorem A_modEq (t : ℝ) (ht : 0 ≤ t) (h : x ≡ y [MOD 2^b]) : A t b x = A t b y := by
  suffices ∀ x y, x ≡ y [MOD 2^b] → A t b y ≤ A t b x from
    le_antisymm (this _ _ h.symm) (this _ _ h)
  intro x y h
  obtain ⟨a,w,e,p,hp⟩ := A_run t ht b x
  obtain ⟨_,q,_⟩ := (A_stable t ht p hp).transfer y h
  rw [hp]
  exact A_le t ht q

theorem A_mod (t : ℝ) (ht : 0 ≤ t) (x b : ℕ) : A t b (x%2^b) = A t b x :=
  A_modEq t ht (Nat.mod_mod _ _)

theorem A_shift (t : ℝ) (ht : 0 ≤ t) (x b j : ℕ) : A t b (x+2^b*j) = A t b x :=
  A_modEq t ht (by simp [Nat.ModEq])

theorem A_free (b x : ℕ) : A 0 b x = best b x := by
  apply le_antisymm
  · obtain ⟨_,p⟩ := best_run b x
    obtain ⟨_,q⟩ := trace_of_runs p
    simpa using A_le 0 le_rfl q
  obtain ⟨_,_,_,p,h⟩ := A_run 0 le_rfl b x
  simpa [h] using (Nat.cast_le (α:=ℝ) |>.mpr (best_le p.runs))

end Bounds.Price
