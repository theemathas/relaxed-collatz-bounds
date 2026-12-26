import Bounds.LadderPriceRecordChain
import Bounds.PriceTest
import Bounds.PriceCount

/-!
# Short tests on the two counters

At a tilted record the exact state is one of two nearby integers.
The counters a,e are recorded in bins of width H. Using the record
H levels later gives a weighted test through between H and WH halvings.
-/

namespace Bounds.Price.Certificate
open Density RelaxedCollatz Finset
open Speed (read)

def width (B C : ℕ) : ℕ := 2*B*C+1

def Seen (t c : ℝ) (H W i u v x : ℕ) : Prop :=
  ∃ r < H, ∃ s < H, ∃ l < 2, Window t (1/c) H (W*H)
    (read (u*H+r) (i*H+ticks t c (u*H+r) (v*H+s)) x+l)

open scoped Classical

variable {t c : ℝ} {a b e d i j x B C H W m u : ℕ} {f g w : ℕ → ℕ}

private theorem mark_difference (ht : 0 ≤ t) (hc : 2 ≤ c)
    (hC : 2*c*(1+t) ≤ C) (hH : 0 < H)
    (hab : a ≤ b) (hed : e ≤ d) (he : d-e ≤ b-a) (hup : b ≤ a+2*B*H) :
    let n := i+H+ticks t c b d - (i+ticks t c a e)
    H ≤ n ∧ n ≤ width B C * H ∧ ((b-a:ℕ):ℝ)+t*(d-e:ℕ) ≤ 1/c * n := by
  let n := i+H+ticks t c b d - (i+ticks t c a e)
  have hm := ticks_mono ht hc hab hed
  have h₁ : ticks t c a e + n = ticks t c b d + H := by unfold n; omega
  have hu := ticks_extra ht hc hC hup (show d ≤ e+2*B*H by omega)
  refine ⟨show H ≤ n by omega,show n ≤ width B C * H from ?_,?_⟩
  · rw [width,Nat.succ_mul,show 2*B*C*H=C*(2*B*H) by ring]
    omega
  · have h₁' : (↑(ticks t c a e):ℝ)+n=ticks t c b d+H := by exact_mod_cast h₁
    have hcp : 0 < c := by linarith
    have h₂ : (↑(ticks t c a e):ℝ) < c*((a:ℝ)+t*e)+1 := Nat.ceil_lt_add_one (by positivity)
    have h₃ : c*((b:ℝ)+t*d) ≤ ticks t c b d := Nat.le_ceil _
    have h₄ : (1:ℝ) ≤ H := by exact_mod_cast hH
    rw [Nat.cast_sub hab,Nat.cast_sub hed,one_div,← div_eq_inv_mul,le_div_iff₀ hcp]
    linarith only [h₁',h₂,h₃,h₄]

private theorem seen (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C) (hH : 0 < H)
    (hf : Chain t c x a (m*H) f g w) (hi : i < m)
    (hg : f (i*H+H) ≤ f (i*H)+2*B*H) :
    Seen t c H (width B C) i (f (i*H)/H) (g (i*H)/H) x := by
  have hi' : i*H+H ≤ m*H :=
    (Nat.succ_mul i H).symm.trans_le (Nat.mul_le_mul_right H hi)
  have he := Nat.le_add_right (i*H) H
  have hseg := hf.segment ht hc he hi'
  have hh := mark_difference (i:=i*H) ht hc hC hH (hf.mono he) (hf.gm he) (hf.lip he) hg
  obtain ⟨l,hl,hm⟩ := (hf.initial (i*H) (by omega)).read
  refine ⟨f (i*H)%H,Nat.mod_lt _ hH,g (i*H)%H,Nat.mod_lt _ hH,l,by omega,?_⟩
  rw [mul_comm (f (i*H)/H), add_comm (H*(f (i*H)/H)), Nat.mod_add_div,
    mul_comm (g (i*H)/H), add_comm (H*(g (i*H)/H)), Nat.mod_add_div]
  change Window _ _ _ _ (3^(f (i*H))*x/2^(clock t c f g (i*H))+l)
  rw [←hm]
  exact ⟨_,hh.1,hh.2.1,(A_le t ht hseg).trans hh.2.2⟩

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

theorem segments {y : ℕ} (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C)
    (hH : 0 < H) (hB : 0 < B) (p : Trace x a b y e) (ha : a ≤ B*m*H)
    (hm : m*H+ticks t c a e ≤ b) :
    Many B 2 m (Seen t c H (width B C)) x := by
  obtain ⟨f,g,w,hf⟩ := chain ht hc p hm
  have hb (i : ℕ) := (hf.le i).trans ha
  refine ⟨fun i => f (i*H)/H,fun i => g (i*H)/H,fun i j hij => Nat.div_le_div_right
    (hf.mono (Nat.mul_le_mul_right H hij)),fun i j hij => Nat.div_le_div_right
    (hf.gm (Nat.mul_le_mul_right H hij)),fun i => ?_,fun i => ?_,?_⟩
  · exact (Nat.div_le_div_right (hb _)).trans (by rw [Nat.mul_div_cancel _ hH])
  · exact (Nat.div_le_div_right ((hf.gl _).trans (hb _))).trans (by rw [Nat.mul_div_cancel _ hH])
  apply (small_jumps hH hB hf.mono (hb _)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,seen ht hc hC hH hf (mem_range.mp hi) hg⟩

end Bounds.Price.Certificate
