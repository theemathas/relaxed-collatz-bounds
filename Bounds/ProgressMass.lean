import Bounds.ProgressResidue

/-! Inject the successful selected words into one ternary class. -/
noncomputable section
namespace Bounds.Progress
open Resample Tao Finset Prefix
open scoped Classical

variable {N a b r e z : ℕ} {C : ℝ}

def freq (e a b : ℕ) := Classical.choose (multiplier e a b)

def chosen (N r e a b : ℕ) (P : ℕ → ℕ → Prop) :=
  ∑ w ∈ words b r, ∑ j ∈ range (span N b),
    units (P b (site (3^(e+r)) j (shifted r e b (freq e a b) w)))

def packed (N r e a : ℕ) (P : ℕ → ℕ → Prop) (b : ℕ) :=
  ∑ w ∈ words b r, ∑ i ∈ range (3^e), ∑ j ∈ range (span N b),
    units (P b (place r e b w i j) ∧ post r e b w i j ≡ a [MOD 3^e])

theorem pack_le (N r e a b : ℕ) (hr : 0<r) (P : ℕ → ℕ → Prop) :
    chosen N r e a b P ≤ packed N r e a P b := by
  refine sum_le_sum fun w hw => ?_
  obtain ⟨i,hi,he⟩ := split_res r e b (freq e a b) w
  apply le_trans _ (single_le_sum (f:=fun i => ∑ j ∈ range (span N b),
    units (P b (place r e b w i j) ∧ post r e b w i j ≡ a [MOD 3^e]))
    (fun _ _ => sum_nonneg fun _ _ => units_nn _) (mem_range.mpr hi))
  refine sum_le_sum fun j _ => units_mono ?_
  rw [he]
  exact fun h => ⟨h,shifted_post hw hr (Classical.choose_spec (multiplier ..)) he j⟩

theorem fit {b j N : ℕ} (e : ℕ) (hj : j < span N b) :
    2^b * 3^e * (j+2) ≤ 3^e*N := by
  rw [mul_comm (2^b),mul_assoc]
  exact Nat.mul_le_mul_left _ (fit_span hj)

def successes (C : ℝ) (N e a z : ℕ) :=
  Density.mass N (fun x => hit C (3^e*N) z (3^e*x+a))

theorem class_count (ha : a < 3^e) (P : ℕ → Prop) (N : ℕ) :
    Density.mass (3^e*N) (fun x => P x ∧ x ≡ a [MOD 3^e]) ≤
    Density.mass N (fun x => P (3^e*x+a)) := by
  have hh (x : ℕ) (hx : x ≡ a [MOD 3^e]) : 3^e*(x/3^e)+a=x := by
    have he : x%3^e = a := Eq.trans hx (Nat.mod_eq_of_lt ha)
    rw [←he,add_comm,Nat.mod_add_div]
  rw [Density.mass,Density.mass,Nat.cast_le]
  apply card_le_card_of_injOn (fun x => x/3^e)
  · intro x hx
    simp only [mem_coe,mem_filter,mem_range] at hx ⊢
    rw [hh x hx.2.2,Nat.div_lt_iff_lt_mul (by positivity),mul_comm N]
    exact ⟨hx.1,hx.2.1⟩
  intro x hx y hy he
  simp only [mem_coe,mem_filter] at hx hy
  dsimp at he
  exact (hh x hx.2.2).symm.trans (by rw [he]; exact hh y hy.2.2)

theorem selected (hr : 0 < r) (ha : a < 3^e) (S : Finset ℕ) (N z : ℕ) (C : ℝ) :
    (∑ b ∈ S, chosen N r e a b (land (3^e*N) r z C)) ≤ successes C N e a z := by
  apply le_trans (sum_le_sum fun b _ => pack_le N r e a b hr _)
  apply le_trans _ (class_count ha (hit C (3^e*N) z) N)
  have hs : (pack S (span N) r e).image (readAt r e) ⊆ range (3^e*N) := by
    intro x hx
    obtain ⟨⟨b,w,i,j⟩,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨_,hw,hi,hj⟩ := mem_pack.mp hu
    exact mem_range.mpr (post_lt hr hw hi (fit e hj))
  rw [Density.mass_eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f:=fun x => units
    (hit C (3^e*N) z x ∧ x ≡ a [MOD 3^e])) (fun _ _ _ => units_nn _))
  rw [sum_image (read_inj hr),pack,sum_sigma]
  refine sum_le_sum fun b hb => ?_
  rw [packed,sum_product]
  refine sum_le_sum fun w hw => ?_
  rw [sum_product]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => units_mono ?_
  rintro ⟨hp,he⟩
  refine ⟨land_hit (b:=b) (r:=r) ?_,he⟩
  change land _ _ _ _ _ (ordinary^[b+r] (2*post r e b w i j+1))
  rw [post_run hr hw]
  exact hp

end Bounds.Progress
