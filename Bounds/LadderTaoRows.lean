import Bounds.LadderTaoConvolution
import Bounds.LadderTaoTruncate
import Bounds.LadderTaoSlab

/-!
# A uniform prefix-slice estimate

A word is cut after reading l bits in reverse order. Each count j
of ones in this prefix contributes one slice.
-/

noncomputable section
namespace Bounds.Tao
open Finset
open scoped Classical

variable {A R d m j s l r P : ℕ} {C : ℝ} {f : ℤ → ℂ} {δ : ℤ}

def test (f : ℤ → ℂ) (δ : ℤ) (z : ℕ) : ℂ := f (z+δ) - f z

def row (f : ℤ → ℂ) (δ : ℤ) (r s j : ℕ) (v : Word) :=
  ∑ w ∈ words s r, test f δ (2^s*value v + 3^j*value w)

def noise (A R P : ℕ) (C : ℝ) :=
  4*q₀^R+2*(layers R:ℝ)/P+2*C*(P+1)/((R:ℝ)/40)^A

theorem q₀_pos : 0 < q₀ := by norm_num [q₀]

theorem noise_nonneg (A R P : ℕ) (hc : 0 ≤ C) : 0 ≤ noise A R P C := by
  have := q₀_pos
  unfold noise
  positivity

theorem triv_sum {α : Type} {g : α → ℂ} (t : Finset α)
    {a : ℝ} (h : ∀ w ∈ t, ‖g w‖ ≤ a) : ‖∑ w ∈ t, g w‖ ≤ t.card*a := by
  rw [←nsmul_eq_mul,←sum_const]
  exact (norm_sum_le ..).trans (sum_le_sum h)

theorem test_le (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℤ) (z : ℕ) : ‖test f δ z‖ ≤ 2 :=
  (norm_sub_le ..).trans (by linarith only [hf (z+δ),hf z])

theorem words_subset (s r : ℕ) : words s r ⊆ (range s).powersetCard r :=
  filter_subset _ _

theorem words_card (s r : ℕ) : (words s r).card ≤ 2^s := by
  have h : words s r ⊆ (range s).powerset := fun _ h =>
    mem_powerset.mpr (mem_words.mp h).1
  simpa using card_le_card h

theorem row_le (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℤ) (r s j : ℕ) (v : Word) :
    ‖row f δ r s j v‖ ≤ (2:ℝ)^s*2 := by
  apply (triv_sum _ (fun w _ => test_le hf _ _)).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast words_card s r) (by positivity)

theorem cut_le (h : Raw A C) (hc : 0 ≤ C)
    (hr : R=j+r) (hd : R=m+d) (hd' : 9*d ≤ m)
    (hj : 8*j < 7*R) (hs : (3:ℕ)^R ≤ 2^l)
    (hp : Periodic R f) (hf : ∀ x, ‖f x‖ ≤ 1) (hδ : 3^m ∣ δ) (s P : ℕ) :
    ‖∑ v ∈ cut l j P, row f δ r s j v‖ ≤
      (2:ℝ)^(s+l)*(2*C*(P+1)/((R:ℝ)/40)^A) := by
  have he := osc hp hf (prefix_energy s l j P hs)
    (suffix h hc hr hd (by omega) hδ s) (by positivity)
    (div_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr (show d ≤ r by omega))) _))
  unfold row test
  push_cast
  unfold carrier at he
  apply he.trans
  have h₁ : 0 < (R:ℝ)/40 := by
    have : 0 < R := by omega
    positivity
  have h₂ : (R:ℝ)/40 ≤ r-d := by
    have h₃ : (R:ℝ)+40*d ≤ 40*r := by exact_mod_cast (show R+40*d ≤ 40*r by omega)
    linarith only [h₃]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (pow_pos h₁ _) (pow_le_pow_left₀ h₁.le h₂ _))
    (by positivity))
  rw [pow_add]
  exact le_of_eq (by ring)

theorem slice_le (h : Raw A C) (hc : 0 ≤ C)
    (hr : R=j+r) (hd : R=m+d) (hd' : 9*d ≤ m)
    (hp : Periodic R f) (hf : ∀ x, ‖f x‖ ≤ 1) (hδ : 3^m ∣ δ)
    (s : ℕ) (hP : 0 < P) :
    ‖∑ v ∈ (range (layers R)).powersetCard j, row f δ r s j v‖ ≤
      (2:ℝ)^(s+layers R)*noise A R P C := by
  have h₁ : 0 ≤ 2*C*(P+1)/((R:ℝ)/40)^A := by positivity
  have h₂ : 0 ≤ 2*(layers R:ℝ)/P := by positivity
  have h₃ : 0 ≤ 4*q₀^R := by have := q₀_pos; positivity
  rcases le_or_gt (7*R) (8*j) with hj|hj
  · apply (triv_sum _ (fun v _ => row_le hf δ r s j v)).trans
    apply le_trans (mul_le_mul_of_nonneg_right (leading le_rfl hj) (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (show 4*q₀^R ≤ noise A R P C by unfold noise; linarith only [h₁,h₂])
      (by positivity))
    rw [pow_add]
    exact le_of_eq (by ring)
  have hd₁ := cut_le h hc hr hd hd' hj (layers_lower R) hp hf hδ s P
  have hd₂ : ‖∑ v ∈ discarded (layers R) j P, row f δ r s j v‖ ≤
      2^(s+layers R)*(2*(layers R:ℝ)/P) := by
    apply (triv_sum _ (fun v _ => row_le hf δ r s j v)).trans
    apply le_trans (mul_le_mul_of_nonneg_right
      (discarded_card (layers R) j hP) (by positivity))
    rw [pow_add]
    exact le_of_eq (by ring)
  have he := sum_filter_add_sum_filter_not ((range (layers R)).powersetCard j)
    (fun v => value v ≤ 2^(layers R)*P) (row f δ r s j)
  simp only [not_le] at he
  rw [←he]
  apply (norm_add_le ..).trans
  apply le_trans (add_le_add hd₁ hd₂)
  unfold noise
  linarith only [mul_nonneg (show 0 ≤ (2:ℝ)^(s+layers R) by positivity) h₃]

theorem sliced_test (h : Raw A C) (hc : 0 ≤ C) (hd : R=m+d) (hd' : 9*d ≤ m)
    (hp : Periodic R f) (hf : ∀ x, ‖f x‖ ≤ 1) (hδ : 3^m ∣ δ)
    (b : ℕ) (hP : 0 < P) :
    ‖∑ w ∈ words b R, test f δ (value w)‖ ≤ (R+1:ℝ)*(2^b*noise A R P C) := by
  have nn := noise_nonneg A R P hc
  rcases le_or_gt b (layers R) with hb|hb
  · apply (triv_sum _ (fun w _ => test_le hf _ _)).trans
    have h₁ : ((words b R).card:ℝ) ≤ 2*q₀^R*2^b :=
      (Nat.cast_le.mpr (card_le_card (words_subset b R))).trans (leading hb (by omega))
    have h₂ : 4*q₀^R ≤ noise A R P C := by
      unfold noise
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2:ℝ)^b),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^b) nn)]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hb.le
  rw [sum_split (test f δ) (by omega : 0<s)]
  apply (triv_sum _ (a:=(2:ℝ)^(s+layers R)*noise A R P C)
    (fun j hj => slice_le h hc (by have := mem_range.mp hj;omega : R=j+(R-j)) hd hd'
      hp hf hδ s hP)).trans
  rw [card_range]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (by positivity) nn)

end Bounds.Tao
