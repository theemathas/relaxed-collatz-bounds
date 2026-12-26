import Bounds.LiftSite

/-! Count successful or unsuccessful lifted paths without overlap. -/
noncomputable section
namespace Bounds.Resample
open Tao Finset Prefix
open scoped Classical

variable {b r c N i j s x y : ℕ} {w : Word}

def place (r c b : ℕ) (w : Word) (i j : ℕ) :=
  site (3^(c+r)) j (res r b w + 3^r*i)

theorem pos_lt (hi : i < 3^c) (r b : ℕ) (w : Word) :
    res r b w + 3^r*i < 3^(c+r) := by
  rw [add_comm c,pow_add]
  linarith only [show 3^r*(i+1) ≤ 3^r*3^c from Nat.mul_le_mul_left _ hi,res_lt r b w]

theorem place_mod (r c b : ℕ) (w : Word) (i j : ℕ) :
    place r c b w i j ≡ res r b w [MOD 3^r] := by
  apply Nat.ModEq.trans ((site_mod ..).of_dvd (pow_dvd_pow 3 (show r ≤ c+r by omega)))
  simp [Nat.ModEq]

theorem place_lo (r c b : ℕ) (w : Word) (i j : ℕ) :
    3^r ≤ place r c b w i j := by
  apply le_trans _ (site_lo ..)
  exact le_trans (Nat.pow_le_pow_right (by decide : 0<3) (show r ≤ c+r by omega))
    (le_trans (by omega : 3^(c+r) ≤ 2*3^(c+r)) (Nat.le_mul_of_pos_right _ (by omega)))

def post (r c b : ℕ) (w : Word) (i j : ℕ) :=
  src r b (place r c b w i j) w

theorem post_eq (hr : 0 < r) (hw : w ∈ words b r) (c i j : ℕ) :
    2^b*place r c b w i j = 3^r*(2*post r c b w i j+1) + value w :=
  src_eq hw hr (place_lo ..) (place_mod ..)

theorem post_lt (hr : 0 < r) (hw : w ∈ words b r) (hi : i < 3^c)
    (hn : 2^b * 3^c * (j+2) ≤ N) : post r c b w i j < N := by
  apply src_lt hw hr (place_lo ..) (place_mod ..)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (site_hi (pos_lt hi r b w) j) (by positivity))
  rw [pow_add]
  linarith only [Nat.mul_le_mul_left (2*3^r) hn]

theorem post_run (hr : 0 < r) (hw : w ∈ words b r) (c i j : ℕ) :
    ordinary^[b+r] (2*post r c b w i j+1) = place r c b w i j :=
  (rewind hw (post_eq hr hw c i j)).2.2

abbrev Label := Σ _ : ℕ, Word × ℕ × ℕ

def pack (S : Finset ℕ) (J : ℕ → ℕ) (r c : ℕ) : Finset Label :=
  S.sigma fun b => words b r ×ˢ (range (3^c) ×ˢ range (J b))

def readAt (r c : ℕ) (u : Label) :=
  post r c u.1 u.2.1 u.2.2.1 u.2.2.2

variable {S : Finset ℕ} {J : ℕ → ℕ}

theorem mem_pack : (⟨b,w,i,j⟩ : Label) ∈ pack S J r c ↔
    b ∈ S ∧ w ∈ words b r ∧ i < 3^c ∧ j < J b := by
  simp [pack]

theorem read_inj (hr : 0 < r) :
    Set.InjOn (readAt r c) (pack S J r c : Set Label) := by
  rintro ⟨b,w,i,j⟩ hu ⟨a,v,k,l⟩ hv he
  obtain ⟨_,hw,hi,_⟩ := mem_pack.mp hu
  obtain ⟨_,hv,hk,_⟩ := mem_pack.mp hv
  change post r c b w i j = post r c a v k l at he
  have h := post_eq hr hw c i j
  have h' := post_eq hr hv c k l
  rw [he] at h
  have ha := stop_le hw hv h h' (site_odd ..)
  have hb := stop_le hv hw h' h (site_odd ..)
  obtain rfl : a = b := le_antisymm ha hb
  obtain rfl : v = w := (rewind hv h').2.1.symm.trans (rewind hw h).2.1
  have he' := Nat.eq_of_mul_eq_mul_left (show 0 < 2^a by positivity) (h.trans h'.symm)
  obtain ⟨rfl,hk'⟩ := site_inj (pos_lt hi r a v) (pos_lt hk r a v) he'
  obtain rfl := Nat.eq_of_mul_eq_mul_left (show 0 < 3^r by positivity) (Nat.add_left_cancel hk')
  rfl

def units (p : Prop) : ℝ := if p then 1 else 0
theorem units_true (p : Prop) (h : p) : units p = 1 := if_pos h
theorem units_false (p : Prop) (h : ¬p) : units p = 0 := if_neg h
theorem units_nn (p : Prop) : 0 ≤ units p := by unfold units; split <;> norm_num
theorem units_mono {p q : Prop} (h : p → q) : units p ≤ units q := by
  unfold units
  split
  · rw [if_pos (h ‹p›)]
  split <;> norm_num

def stack (J : ℕ → ℕ) (r c : ℕ) (P : ℕ → ℕ → Prop) (b : ℕ) :=
  ∑ w ∈ words b r, ∑ i ∈ range (3^c), ∑ j ∈ range (J b),
    units (P b (place r c b w i j))

theorem count (hr : 0 < r)
    (fit : ∀ b ∈ S, ∀ j < J b, 2^b * 3^c * (j+2) ≤ N)
    {P : ℕ → ℕ → Prop} {Q : ℕ → Prop}
    (h : ∀ b ∈ S, ∀ x, P b (ordinary^[b+r] (2*x+1)) → Q x) :
    (∑ b ∈ S, stack J r c P b) ≤ Density.mass N Q := by
  have hs : (pack S J r c).image (readAt r c) ⊆ range N := by
    intro x hx
    obtain ⟨⟨b,w,i,j⟩,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hb,hw,hi,hj⟩ := mem_pack.mp hu
    exact mem_range.mpr (post_lt hr hw hi (fit b hb j hj))
  rw [Density.mass_eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f:=fun x => units (Q x))
    (fun _ _ _ => units_nn _))
  rw [sum_image (read_inj hr),pack,sum_sigma]
  refine sum_le_sum fun b hb => ?_
  rw [stack,sum_product]
  refine sum_le_sum fun w hw => ?_
  rw [sum_product]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => units_mono ?_
  intro hp
  apply h b hb
  change P b (ordinary^[b+r] (2*post r c b w i j+1))
  rw [post_run hr hw]
  exact hp

end Bounds.Resample
