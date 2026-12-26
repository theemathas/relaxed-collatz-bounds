import Bounds.SpeedCountSites

/-! Either many short chunks are flat, or many blocks contain
frequent increases and have controlled growth over a longer window. -/

namespace Bounds.Speed
open Finset

variable {f : ℕ → ℕ} {B L A m n k H : ℕ}

private def active (f : ℕ → ℕ) (z : ℕ) : ℕ :=
  if 20 ≤ z ∧ 14 ≤ f z ∧ f z < f (z+1) then 1 else 0

private def score (f : ℕ → ℕ) (z : ℕ) : ℕ :=
  min z 20 + min (f z) 14 + ∑ y ∈ range z, active f y

private lemma score_step (hf : Monotone f) (z : ℕ) :
    score f z + (if f (z+1) = f z then 0 else 1) ≤ score f (z+1) := by
  have h := hf (Nat.le_succ z)
  change f z ≤ f (z+1) at h
  unfold score active
  rw [sum_range_succ]
  split_ifs <;> omega

private lemma score_chunk (hf : Monotone f) (z h : ℕ) :
    score f z + (if f (z+h) = f z then 0 else 1) ≤ score f (z+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc]
    have hs := score_step hf (z+h)
    split_ifs at ih hs ⊢ <;> omega

private lemma chunks_score (hf : Monotone f) (M H : ℕ) :
    M ≤ ((range M).filter (fun j => f (j*H+H)=f (j*H))).card + score f (M*H) := by
  have he (q : ℕ) :
      ((range q).filter (fun j => f (j*H+H)=f (j*H))).card =
        ∑ j ∈ range q, if f (j*H+H)=f (j*H) then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
  rw [he]
  induction M with
  | zero => omega
  | succ M ih =>
    rw [sum_range_succ, Nat.succ_mul M]
    have h := score_chunk hf (M*H) H
    split_ifs at h ⊢ <;> omega

private lemma sites_total (f : ℕ → ℕ) (m n : ℕ) :
    ∑ z ∈ range (m*n), active f z = ∑ i ∈ range m, (sites f n i).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← sum_range_add_sum_Ico (active f)
      (Nat.mul_le_mul_right n (Nat.le_succ m)), ih]
    congr 1
    unfold sites active
    rw [sum_boole, Nat.cast_id]

private lemma sites_lower (hf : Monotone f) (hk : 1000 ≤ k) (hn : n=k*H)
    (h : 2*((range (m*k)).filter (fun j => f (j*H+H)=f (j*H))).card < m*k) :
    3 * (m*k) ≤ 8 * ∑ i ∈ range m, (sites f n i).card := by
  have hm : 0 < m := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at h
    omega
  have hmk := Nat.le_mul_of_pos_left k hm
  have hl := chunks_score hf (m*k) H
  unfold score at hl
  rw [mul_assoc m, ← hn, sites_total] at hl
  omega

private lemma lag (hbound : ∀ z, f z ≤ B*m*n) (L : ℕ) :
    ∑ i ∈ range m, f ((i+L)*n) ≤ (∑ i ∈ range m, f (i*n)) + L*(B*m*n) := by
  have hi : ∑ i ∈ range L, f ((m+i)*n) ≤ L*(B*m*n) := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul (range L)
      (fun i => f ((m+i)*n)) (B*m*n) (fun _ _ => hbound _)
  have h₁ := sum_range_add (fun i => f (i*n)) L m
  have h₂ := sum_range_add (fun i => f (i*n)) m L
  simp only [Nat.add_comm L] at h₁
  omega

private def good (f : ℕ → ℕ) (n H L A i : ℕ) : Prop :=
  n ≤ 8*H*(sites f n i).card ∧ f ((i+L)*n) ≤ f (i*n)+A*n

private instance (f : ℕ → ℕ) (n H L A i : ℕ) : Decidable (good f n H L A i) := by
  unfold good
  infer_instance

private lemma block_charge (hf : Monotone f) (hA : A = 16*H*B*L) (i : ℕ) :
    A * (sites f n i).card + f (i*n) ≤
      2*B*L*n + A*n*(if good f n H L A i then 1 else 0) + f ((i+L)*n) := by
  have hle : (sites f n i).card ≤ n := by
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ico, Nat.succ_mul]
    omega
  have hs := Nat.mul_le_mul_left A hle
  have hf' := hf (Nat.mul_le_mul_right n (Nat.le_add_right i L))
  by_cases h : good f n H L A i
  · rw [if_pos h, mul_one]
    omega
  · rw [if_neg h, mul_zero]
    by_cases hx : n ≤ 8*H*(sites f n i).card
    · have hn : ¬ (f ((i+L)*n) ≤ f (i*n)+A*n) := fun hh => h ⟨hx,hh⟩
      omega
    · have he : A * (sites f n i).card ≤ 2*B*L*n := by
        rw [hA]
        convert Nat.mul_le_mul_left (2*B*L) (le_of_not_ge hx) using 1
        ring
      omega

private lemma sites_upper (hf : Monotone f) (hbound : ∀ z, f z ≤ B*m*n)
    (hA : A = 16*H*B*L) :
    A * (∑ i ∈ range m, (sites f n i).card) ≤
      3 * (B * L * n * m) + A*n*((range m).filter (good f n H L A)).card := by
  have h := sum_le_sum (s := range m) (fun i _ => block_charge (n:=n) hf hA i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_id, sum_boole] at h
  have he := lag hbound L
  linarith

/-- Flat chunks or many blocks with frequent late increases and bounded
growth over the next `L` blocks. -/
theorem chunks {f : ℕ → ℕ} {B L A m n k H : ℕ}
    (hf : Monotone f) (hbound : ∀ z, f z ≤ B*m*n)
    (hH : 0 < H) (hL : 0 < L) (hB : 0 < B) (hk : 1000 ≤ k)
    (hn : n=k*H) (hA : A=16*H*B*L) :
    m*k ≤ 2*((range (m*k)).filter (fun j => f (j*H+H)=f (j*H))).card ∨
    m ≤ 8*H*((range m).filter (fun i => n ≤ 8*H*(sites f n i).card ∧
      f ((i+L)*n) ≤ f (i*n)+A*n)).card := by
  apply or_iff_not_imp_left.mpr
  intro h
  have h₁ := sites_lower hf hk hn (lt_of_not_ge h)
  have h₂ := sites_upper hf hbound hA
  have h₃ : 6 * (B*L*n*m) ≤ A * ∑ i ∈ range m, (sites f n i).card := by
    rw [hA]
    conv_lhs => rw [hn]
    linarith only [Nat.mul_le_mul_left (2*H*B*L) h₁]
  have h₄ := h₃.trans h₂
  change m ≤ 8*H*((range m).filter (good f n H L A)).card
  have hn' : 0 < n := hn.symm ▸ Nat.mul_pos (by omega) hH
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*B*L*n by positivity)
  have h₅ : A*n = 2*B*L*n * (8*H) := by rw [hA]; ring
  rw [h₅] at h₄
  linarith only [h₄, Nat.zero_le (B*L*n*m)]

end Bounds.Speed
