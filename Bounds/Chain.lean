import Bounds.Strips

/-! Verify a chain of affine strips across a slab. Each reached height
is interpolated between the two recorded endpoint heights. The parser
and search are immaterial to the proof. -/

namespace Bounds

def mix (z X Y : ℚ) := (1-z)*X + z*Y

theorem mix_same (z X : ℚ) : mix z X X = X := by unfold mix; ring

theorem mix_le {z X X' Y Y' : ℚ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hX : X ≤ X') (hY : Y ≤ Y') : mix z X Y ≤ mix z X' Y' :=
  add_le_add (mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hz'))
    (mul_le_mul_of_nonneg_left hY hz)

theorem mix_hi (r : Region) (z l h : ℚ) :
    mix z (r.hi l) (r.hi h) = r.hi (mix z l h) := by
  unfold Region.hi mix
  ring

theorem mix_lo (r : Region) (z l h : ℚ) :
    mix z (r.lo l) (r.lo h) = r.lo (mix z l h) := by
  unfold Region.lo mix
  ring

def chain (R : Array Region) (l h : ℚ) : ℚ → ℚ → List ℕ → Bool
  | _, _, [] => false
  | X, Y, i::is =>
    match R[i]? with
    | none => false
    | some r =>
      let cap := r.cap l
      let U := min (r.hi l) cap
      let V := min (r.hi h) cap
      r.usable l && r.lo l ≤ X && r.lo h ≤ Y &&
        ((8 ≤ U && 8 ≤ V) || chain R l h U V is)

/-- The lower endpoint of each newly used strip need only be at or
below the preceding heights at l and h. Clipping the upper endpoints
by the cap still gives an admissible interpolated height. -/
theorem chain_sound {k u : ℕ} {R : Array Region}
    (hr : ∀ r ∈ R, Region.Sound k u r)
    {l h z d X Y : ℚ} {is : List ℕ}
    (hc : chain R l h X Y is = true)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hl : l ≤ mix z l h)
    (hd : mix z X Y ≤ d) (hd' : d ≤ 8) :
    Choice k u (mix z l h) d := by
  induction is generalizing X Y with
  | nil => contradiction
  | cons i is ih =>
    rw [chain] at hc
    cases he : R[i]? with
    | none => simp [he] at hc
    | some r =>
      simp only [he,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hu,hX⟩,hY⟩,ht⟩ := hc
      let U := min (r.hi l) (r.cap l)
      let V := min (r.hi h) (r.cap l)
      rcases le_or_gt d (mix z U V) with hU|hU
      · apply hr r (Array.mem_of_getElem? he) l _ d hl hu
        · rw [← mix_lo]
          exact (mix_le hz hz' hX hY).trans hd
        · rw [← mix_hi]
          exact hU.trans (mix_le hz hz' (min_le_left _ _) (min_le_left _ _))
        · exact hU.trans ((mix_le hz hz' (min_le_right _ _) (min_le_right _ _)).trans
            (mix_same z _).le)
      · rcases ht with ⟨h1,h2⟩|ht
        · have hb : 8 ≤ mix z U V :=
            (mix_same z 8).symm.le.trans (mix_le hz hz' h1 h2)
          exact absurd (hd'.trans hb) hU.not_ge
        · exact ih ht hU.le

def slabs (R : Array Region) : ℚ → List (ℚ × List ℕ) → Bool
  | _, [] => false
  | l, (h,is)::tail => l < h && chain R l h 1 1 is && (2 ≤ h || slabs R h tail)

theorem slabs_sound {k u : ℕ} {R : Array Region}
    (hr : ∀ r ∈ R, Region.Sound k u r)
    {l t d : ℚ} {ss : List (ℚ × List ℕ)}
    (hc : slabs R l ss = true)
    (ht : l ≤ t) (ht' : t ≤ 2) (hd : 1 ≤ d) (hd' : d ≤ 8) :
    Choice k u t d := by
  induction ss generalizing l with
  | nil => contradiction
  | cons pair tail ih =>
    rcases pair with ⟨h,is⟩
    simp only [slabs,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hl,hchain⟩,htail⟩ := hc
    rcases le_or_gt t h with hth|hth
    · let z := (t-l)/(h-l)
      have hp : 0 < h-l := sub_pos.mpr hl
      have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ht) hp.le
      have hz' : z ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
      have he : mix z l h = t := by
        unfold mix z
        field_simp
        ring
      rw [← he]
      exact chain_sound hr hchain hz hz' (by rwa [he])
        (by rwa [mix_same]) hd'
    · exact ih (htail.resolve_left (by linarith)) hth.le

end Bounds
