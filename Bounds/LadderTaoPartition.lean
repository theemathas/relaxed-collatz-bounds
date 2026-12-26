import Bounds.LadderTaoCyclic
import Bounds.LadderTaoSlab

/-!
# Forgetting d low positions of the word

Gluing d ordinary ups in front distinguishes every choice of the
halving count and the two pieces. Nonnegative tests only need this
injection direction.
-/

noncomputable section
namespace Bounds.Tao
open Finset

def pairs (b d m : ℕ) : Finset Block :=
  (range (b+1)).sigma fun s => words s d ×ˢ words (b-s) m

def merge (p : Block) := glue p.1 p.2.1 p.2.2

variable {b d m : ℕ} {p q : Block} {w : Word}

theorem mem_pairs : p ∈ pairs b d m ↔ p.1 ≤ b ∧ p.2.1 ∈ words p.1 d ∧
    p.2.2 ∈ words (b-p.1) m := by
  simp only [pairs,mem_sigma,mem_range,mem_product,Nat.lt_succ_iff]

theorem zero_words (hd : 0 < d) (hw : w ∈ words b d) : 0 ∈ w := by
  by_cases hb : b=0
  · obtain ⟨hw,hc,_⟩ := mem_words.mp hw
    have := card_le_card hw
    rw [hc,card_range] at this
    omega
  exact (mem_words.mp hw).2.2.resolve_left hb

theorem merge_mem (hd : 0 < d) (hp : p ∈ pairs b d m) : merge p ∈ words b (d+m) := by
  obtain ⟨hs,hx,hy⟩ := mem_pairs.mp hp
  have hz := zero_words hd hx
  obtain ⟨hx,hx',_⟩ := mem_words.mp hx
  obtain ⟨hy,hy',_⟩ := mem_words.mp hy
  unfold merge
  exact mem_words.mpr ⟨by simpa only [Nat.add_sub_of_le hs] using glue_subset hx hy,
    by rw [card_glue hx,hx',hy'],.inr (mem_union_left _ hz)⟩

theorem merge_le (hm : 0 < m) (hp : p ∈ pairs b d m) (hq : q ∈ pairs b d m)
    (h : merge p=merge q) : q.1 ≤ p.1 := by
  obtain ⟨_,hx,hy⟩ := mem_pairs.mp hp
  obtain ⟨_,hu,_⟩ := mem_pairs.mp hq
  have hz := zero_words hm hy
  have h₁ := left_glue (mem_words.mp hx).1 p.2.2
  change low p.1 (merge p)=p.2.1 at h₁
  by_contra! he
  have h₂ : low p.1 (merge p) ⊂ low q.1 (merge p) := by
    constructor
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hi'.trans he⟩
    intro hu
    have h₃ : p.1 ∈ merge p :=
      mem_union_right _ (mem_image.mpr ⟨0,hz,Nat.add_zero _⟩)
    exact lt_irrefl p.1 (mem_filter.mp (hu (mem_filter.mpr ⟨h₃,he⟩))).2
  have ht := card_lt_card h₂
  rw [h₁,h,merge,left_glue (mem_words.mp hu).1,
    (mem_words.mp hx).2.1,(mem_words.mp hu).2.1] at ht
  exact lt_irrefl _ ht

theorem merge_inj (b d : ℕ) (hm : 0 < m) :
    Set.InjOn merge (pairs b d m : Set Block) := by
  intro p hp q hq he
  change p ∈ pairs b d m at hp
  change q ∈ pairs b d m at hq
  have ht := le_antisymm (merge_le hm hq hp he.symm) (merge_le hm hp hq he)
  obtain ⟨s,w,v⟩ := p
  obtain ⟨t,u,x⟩ := q
  change s=t at ht
  subst t
  change glue s w v=glue s u x at he
  have h₁ : w ⊆ range s := (mem_words.mp (mem_pairs.mp hp).2.1).1
  have h₂ : u ⊆ range s := (mem_words.mp (mem_pairs.mp hq).2.1).1
  have h₃ := congrArg (low s) he
  have h₄ := congrArg (highPart s) he
  rw [left_glue h₁,left_glue h₂] at h₃
  rw [right_glue h₁,right_glue h₂] at h₄
  rw [h₃,h₄]

def avgG (m d : ℕ) (g : ℕ → ℝ) (k : ℕ) :=
  (∑ j ∈ range (3^d), g (k + 3^m*j))/3^d

theorem project (b : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ s ∈ range (b+1), ((words s d).card:ℝ) / 2^s *
      ((∑ w ∈ words (b-s) m, avgG m d g (res m (b-s) w))/2^(b-s))) ≤
    (∑ w ∈ words b (d+m), orbit d m g (res (d+m) b w)/3^d)/2^b := by
  apply (le_div_iff₀ (by positivity)).mpr
  let F (w : Word) := orbit d m g (res (d+m) b w)/3^d
  have hF (w : Word) : 0 ≤ F w :=
    div_nonneg (sum_nonneg (fun _ _ => hg _)) (by positivity)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F)
    (show (pairs b d m).image merge ⊆ words b (d+m) from
      image_subset_iff.mpr fun _ hp => merge_mem hd hp) (fun _ _ _ => hF _))
  rw [sum_image (merge_inj b d hm),pairs,sum_sigma,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro s hs
  have hk := Nat.lt_succ_iff.mp (mem_range.mp hs)
  rw [sum_product]
  have h₁ (v) (hv : v ∈ words s d) :
      (∑ w ∈ words (b-s) m, F (merge ⟨s,v,w⟩)) =
      ∑ w ∈ words (b-s) m, avgG m d g (res m (b-s) w) := by
    apply sum_congr rfl
    intro w hw
    exact congrArg (· / (3:ℝ)^d) (orbit_eq (res_glue hk hv hw) (res_lt ..) d g)
  rw [sum_congr rfl h₁,sum_const,nsmul_eq_mul]
  rw [show (2:ℝ)^b=2^s*2^(b-s) by rw [←pow_add,Nat.add_sub_of_le hk]]
  field_simp

end Bounds.Tao
