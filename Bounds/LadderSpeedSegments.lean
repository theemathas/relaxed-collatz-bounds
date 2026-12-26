import Bounds.LadderSpeedPure
import Bounds.SpeedRecordChain

/-!
# Certifying a tilted segment from its bounded starting bucket

Among sufficiently many consecutive segments at least half have
bounded up count. Their length in halvings lies in an explicit
interval and each starts at one of two affine translates.
-/

namespace Bounds.Speed.Certificate
open Density RelaxedCollatz Finset

def width (B C : ℕ) : ℕ := 2*B*C+1

def Seen (c : ℝ) (H W i u x : ℕ) : Prop :=
  ∃ r < H, ∃ l < 2, Window (1/c) H (W*H)
    (read (u*H+r) (mark c (i*H) (u*H+r)) x+l)

open scoped Classical

variable {c : ℝ} {a b i j x B C H W m u : ℕ} {f w : ℕ → ℕ}

private theorem mark_difference (hc : 2 ≤ c) (hC : c ≤ C)
    (hH : 0 < H) (hab : a ≤ b) (hup : b ≤ a+2*B*H) :
    let n := mark c (i+H) b - mark c i a
    H ≤ n ∧ n ≤ width B C * H ∧ ((b-a:ℕ):ℝ) ≤ 1/c * n := by
  let n := mark c (i+H) b - mark c i a
  have hm := mark_mono hc (i:=i) le_rfl hab
  have ht : mark c (i+H) b = mark c i b + H := by unfold mark; omega
  have h₁ : mark c i a+n=mark c i b+H := by unfold n; omega
  have hu := mark_upper_add hc hC i a (show b-a ≤ 2*B*H by omega)
  rw [Nat.add_sub_of_le hab] at hu
  refine ⟨show H ≤ n by omega,show n ≤ width B C * H from ?_,?_⟩
  · rw [width,Nat.succ_mul,show 2*B*C*H=C*(2*B*H) by ring]
    omega
  · have he : (⌈c*a⌉₊:ℝ)+n=(⌈c*b⌉₊:ℝ)+H := by
      unfold mark at h₁
      exact_mod_cast (show ⌈c*a⌉₊+n=⌈c*b⌉₊+H by omega)
    have h₂ := Nat.ceil_lt_add_one (mul_nonneg (show 0 ≤ c by linarith)
      (Nat.cast_nonneg a))
    have h₃ := Nat.le_ceil (c*b)
    have h₄ : (1:ℝ) ≤ H := by exact_mod_cast hH
    change ((b-a:ℕ):ℝ) ≤ 1/c * n
    rw [Nat.cast_sub hab,one_div,← div_eq_inv_mul,le_div_iff₀ (by linarith)]
    linarith

private theorem seen (hc : 2 ≤ c) (hC : c ≤ C) (hH : 0 < H)
    (hf : Chain c x a (m*H) f w) (hi : i < m)
    (hg : f (i*H+H) ≤ f (i*H)+2*B*H) :
    Seen c H (width B C) i (f (i*H)/H) x := by
  have hi' : i*H+H ≤ m*H :=
    (Nat.succ_mul i H).symm.trans_le (Nat.mul_le_mul_right H hi)
  have hseg := hf.segment hc (Nat.le_add_right (i*H) H) hi'
  have hh := mark_difference (i:=i*H) hc hC hH (hf.mono (Nat.le_add_right _ H)) hg
  obtain ⟨l,hl,he⟩ := (hf.initial (i*H) (by omega)).read
  refine ⟨f (i*H)%H,Nat.mod_lt _ hH,l,by omega,?_⟩
  rw [mul_comm (f (i*H)/H), add_comm (H*(f (i*H)/H)), Nat.mod_add_div]
  change Window _ _ _ (3^(f (i*H))*x/2^(mark c (i*H) (f (i*H)))+l)
  rw [← he]
  exact ⟨_,hh.1,hh.2.1,(Nat.cast_le.mpr (best_le hseg)).trans hh.2.2⟩

private theorem small_jumps (hH : 0 < H) (hB : 0 < B)
    (hf : Monotone f) (hb : f (m*H) ≤ B*m*H) :
    m ≤ 2*((range m).filter (fun i => f (i*H+H) ≤ f (i*H)+2*B*H)).card := by
  let a i := f (i*H+H) - f (i*H)
  have hsum (k : ℕ) : (∑ i ∈ range k, a i) + f 0 = f (k*H) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.succ_mul, add_right_comm,ih]
      exact Nat.add_sub_of_le (hf (Nat.le_add_right ..))
  let P := fun i => f (i*H+H) ≤ f (i*H)+2*B*H
  let s := (range m).filter fun i => ¬P i
  have he := card_filter_add_card_filter_not (s:=range m) P
  rw [card_range] at he
  have hcost : (∑ i ∈ s, 2*B*H) ≤ ∑ i ∈ range m, a i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show s ⊆ range m from filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
    refine sum_le_sum fun i hi => ?_
    have h := (mem_filter.mp hi).2
    unfold P at h
    unfold a
    omega
  rw [sum_const,smul_eq_mul] at hcost
  have h₁ : 2*s.card ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (mul_pos hB hH)
    rw [show 2*s.card*(B*H)=s.card*(2*B*H) by ring,
      show m*(B*H)=B*m*H by ring]
    exact hcost.trans ((Nat.le_add_right _ (f 0)).trans ((hsum m).trans_le hb))
  change m ≤ 2*((range m).filter P).card
  unfold s at h₁
  omega

theorem segments {y : ℕ} (hc : 2 ≤ c) (hC : c ≤ C) (hH : 0 < H) (hB : 0 < B)
    (p : Runs x a b y) (ha : a ≤ B*m*H) (hm : mark c (m*H) a ≤ b) :
    Many B 2 m (Seen c H (width B C)) x := by
  obtain ⟨f,w,hf⟩ := chain hc p hm
  refine ⟨fun i => f (i*H)/H,fun i j hij => Nat.div_le_div_right
    (hf.mono (Nat.mul_le_mul_right H hij)),fun i => ?_,?_⟩
  · exact (Nat.div_le_div_right ((hf.le _).trans ha)).trans (by rw [Nat.mul_div_cancel _ hH])
  apply (small_jumps hH hB hf.mono ((hf.le _).trans ha)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,seen hc hC hH hf (mem_range.mp hi) hg⟩

end Bounds.Speed.Certificate
